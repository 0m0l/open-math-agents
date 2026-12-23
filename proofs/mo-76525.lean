import OMAStatements.S_mo_76525

private theorem coeff_det_ne_zero_iff_isUnit {K G : Type*} [Field K] [Group G]
    [Fintype G] [DecidableEq G] (a : MonoidAlgebra K G) :
    (Matrix.of fun g h : G => a.coeff (g * h⁻¹)).det ≠ 0 ↔ IsUnit a := by
  let b := MonoidAlgebra.basis G K
  have hmatrix : (Matrix.of fun g h : G => a.coeff (g * h⁻¹)) =
      Algebra.leftMulMatrix b a := by
    ext g h
    rw [Algebra.leftMulMatrix_eq_repr_mul, MonoidAlgebra.basis_apply]
    change a.coeff (g * h⁻¹) = (a * MonoidAlgebra.single h 1).coeff g
    simp
  rw [hmatrix, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    Algebra.leftMulMatrix_apply, LinearMap.isUnit_toMatrix_iff, Algebra.lmul_isUnit_iff]

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p hp G _ _ _ x
  have : Finite (MonoidAlgebra (ZMod p) G) :=
    Finite.of_injective (fun a : MonoidAlgebra (ZMod p) G => (a.coeff : G → ZMod p))
      (fun _ _ h => MonoidAlgebra.ext (Finsupp.ext (congrFun h)))
  -- The left-inverse criterion is adapted from `mem_jac` in Jacobson.jacobson_conjecture_of_right_noetherian.lean.
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  simp only [Submodule.mem_bot, sub_eq_zero, mul_assoc, ← mul_add_one,
    ← isUnit_iff_exists_inv', coeff_det_ne_zero_iff_isUnit]

import OMAStatements.S_mo_3315

open OMA.S_mo_3315 in
theorem OMA.solution : type_of% @OMA.S_mo_3315.main := by
  intro R _ _ _ t ht hunit
  have hquot (y : T t) : t • y = 0 := by
    have ht' : Ideal.Quotient.mk (Ideal.span {t}) t = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ht', zero_mul]
  have hpair (y : T t) : t • ((0, y) : M t) = 0 :=
    Prod.ext (smul_zero t) (hquot y)
  constructor
  · intro hfree
    have : Nontrivial (T t) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hunit)
    have h : ((0, 1) : M t) = 0 := (smul_eq_zero_iff_right ht).mp (hpair 1)
    exact one_ne_zero (congrArg Prod.snd h : (1 : T t) = 0)
  · have hvanish (f : Module.Dual R (M t)) (y : T t) : f (0, y) = 0 := by
      apply (smul_eq_zero_iff_right ht).mp
      rw [← map_smul, hpair, map_zero]
    let e : Module.Dual R (M t) ≃ₗ[R] R :=
      { toFun := fun f => f (1, 0)
        invFun := fun r => r • LinearMap.fst R R (T t)
        left_inv := by
          intro f
          apply LinearMap.ext
          rintro ⟨x, y⟩
          have hxy : ((x, y) : M t) = x • ((1, 0) : M t) + (0, y) :=
            Prod.ext (by simp) (by simp)
          calc
            (f (1, 0) • LinearMap.fst R R (T t)) (x, y) = x • f (1, 0) := by
              simp [smul_eq_mul, mul_comm]
            _ = f (x, y) := by
              conv_rhs => rw [hxy]
              rw [map_add, map_smul, hvanish, add_zero]
        right_inv := by intro r; simp
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let b := (Module.Basis.singleton Unit R).map e.symm
    exact ⟨(SymmetricAlgebra.equivMvPolynomial b).trans (MvPolynomial.uniqueAlgEquiv R Unit)⟩

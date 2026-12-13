import OMAStatements.S_mo_3315
import Mathlib

theorem OMA.mo3315_zero {R : Type*} [CommRing R] [IsDomain R] (t : R) (ht : t ≠ 0)
    (φ : Module.Dual R (OMA.S_mo_3315.M t)) (x : OMA.S_mo_3315.T t) : φ (0, x) = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : t • ((0 : R), Ideal.Quotient.mk (Ideal.span {t}) y) = (0 : OMA.S_mo_3315.M t) := by
    ext
    · simp
    · show t • Ideal.Quotient.mk (Ideal.span {t}) y = 0
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t)
  have h2 := congrArg φ h
  rw [map_smul, map_zero, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left ht

theorem OMA.solution : type_of% @OMA.S_mo_3315.main := by
  intro R _ _ _ t ht hnu
  refine ⟨?_, ?_⟩
  · intro hfree
    have hx : (Ideal.Quotient.mk (Ideal.span {t}) (1 : R)) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      intro hd
      exact hnu (isUnit_of_dvd_one hd)
    have h : t • ((0 : R), Ideal.Quotient.mk (Ideal.span {t}) (1 : R)) = (0 : OMA.S_mo_3315.M t) := by
      ext
      · simp
      · show t • Ideal.Quotient.mk (Ideal.span {t}) (1 : R) = 0
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem, mul_one]
        exact Ideal.mem_span_singleton_self t
    rcases smul_eq_zero.1 h with h1 | h1
    · exact ht h1
    · exact hx (congrArg Prod.snd h1)
  · let e : Module.Dual R (OMA.S_mo_3315.M t) ≃ₗ[R] R :=
      { toFun := fun φ => φ (1, 0)
        map_add' := fun φ ψ => rfl
        map_smul' := fun c φ => rfl
        invFun := fun r => r • LinearMap.fst R R (OMA.S_mo_3315.T t)
        left_inv := fun φ => by
          refine LinearMap.ext fun p => ?_
          obtain ⟨a, x⟩ := p
          have hdec : ((a, x) : OMA.S_mo_3315.M t) = a • ((1 : R), (0 : OMA.S_mo_3315.T t)) + (0, x) := by
            ext <;> simp
          simp only [LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul]
          rw [hdec, map_add, map_smul, OMA.mo3315_zero t ht φ x, smul_eq_mul, add_zero]
          first | ring | simp [mul_comm]
        right_inv := fun r => by simp }
    let b : Module.Basis Unit R (Module.Dual R (OMA.S_mo_3315.M t)) :=
      (Module.Basis.singleton Unit R).map e.symm
    exact ⟨(SymmetricAlgebra.equivMvPolynomial b).trans (MvPolynomial.uniqueAlgEquiv R Unit)⟩

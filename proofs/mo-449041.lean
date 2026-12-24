import OMAStatements.S_mo_449041

open OMA.S_mo_449041
open scoped TensorProduct BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_449041.main := by
  classical
  intro K U V I J _ _ _ _ _ _ _ W _ _ A B v ℓ π ι D
  have hcomp : compress ℓ v (tensorAction A B) = ∑ i, (ℓ (A i v)) • B i := by
    apply LinearMap.ext
    intro x
    simp [compress, contraction, tensorAction, insertion, LinearMap.sum_apply, map_sum]
  refine ⟨hcomp, ?_, ?_⟩
  · intro h
    rw [← hcomp, h]
    apply LinearMap.ext
    intro x
    simp [compress, LinearMap.sum_apply, map_sum]
  · intro ε b hv hb
    constructor
    · rw [← hb]
      apply LinearMap.ext
      intro x
      simp only [tensorAction, insertion, LinearMap.comp_apply, LinearMap.sum_apply,
        TensorProduct.mk_apply, TensorProduct.map_tmul, map_sum, LinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hv i, TensorProduct.smul_tmul]
    · rw [← hb, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hv i, map_smul, smul_eq_mul, smul_smul, mul_comm]

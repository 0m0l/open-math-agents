import OMAStatements.S_mo_449041

open scoped TensorProduct BigOperators

namespace OMA.S_mo_449041

theorem complete : type_of% @OMA.S_mo_449041.main := by
  intro K U V I J _ _ _ _ _ _ _ W _ _ A B v l p i D
  classical
  have hcompress : compress l v (tensorAction A B) = ∑ j, (l (A j v)) • B j := by
    ext x
    simp [compress, tensorAction, insertion, contraction, LinearMap.sum_apply]
  refine ⟨hcompress, ?_, ?_⟩
  · intro h
    rw [← hcompress, h]
    ext x
    simp [compress, LinearMap.sum_apply]
  · intro e b hv hb
    have hi : (tensorAction A B).comp (insertion v) = (insertion v).comp b := by
      ext x
      rw [← hb]
      simp only [tensorAction, insertion, LinearMap.comp_apply, LinearMap.sum_apply,
        TensorProduct.mk_apply, TensorProduct.map_tmul, LinearMap.smul_apply]
      simp only [hv]
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun j _ => TensorProduct.smul_tmul (e j) v (B j x)
    refine ⟨hi, ?_⟩
    rw [← hcompress]
    ext x
    have hh := LinearMap.congr_fun hi x
    simpa [compress, contraction, insertion] using congrArg (contraction l) hh

end OMA.S_mo_449041

theorem OMA.solution : type_of% @OMA.S_mo_449041.main :=
  OMA.S_mo_449041.complete

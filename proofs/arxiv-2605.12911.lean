import OMAStatements.S_arxiv_2605_12911

open UniversalEnvelopingAlgebra OMA.S_arxiv_2605_12911

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprim : primitiveCoproduct (ι ℂ (X i)) =
      TensorProduct.tmul ℂ (ι ℂ (X i)) 1 + TensorProduct.tmul ℂ 1 (ι ℂ (X i)) := by
    unfold primitiveCoproduct
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [map_pow, hprim, sq, sq]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, two_smul]
  abel

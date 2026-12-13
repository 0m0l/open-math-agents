import OMAStatements.S_arxiv_2111_14689

open scoped BigOperators MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689.main := by
  intro G _ _ σ n e
  have hmul : MonoidAlgebra.of ℚ G σ * e = e := by
    simp only [e, mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun g => ?_
    simp [map_mul]
  have hzero : (1 - MonoidAlgebra.of ℚ G σ) * e = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_sub, mul_one, hzero, sub_zero]

import OMAStatements.S_oeis_a187772

open OMA.S_oeis_a187772 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a187772.main := by
  intro k _
  have : NeZero k := ⟨by omega⟩
  have h : matMod k (danzerMatrix 2 0) = 1 := by simp [matMod, danzerMatrix, chebSMat]
  have q n : matMod k (danzerMatrix 2 1) ^ n = !![(fib (n+1) - fib n : ZMod k), fib n; fib n, fib (n+1)] := by
    induction n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp_all [pow_succ, matMod, danzerMatrix, chebSMat, danzerBase, Matrix.mul_apply, fib_add_two]
  simp [a187772, a220555, Finset.univ_fin2, h, pisanoPeriod, ← ZMod.natCast_eq_natCast_iff']
  generalize matMod k _ = M at q ⊢
  have o := (M.isUnit_iff_isUnit_det.2 (by rw [← pow_one M, q]; simp)).isOfFinOrder.orderOf_pos
  rw [max_eq_right (a := 1) o]
  refine .symm (IsLeast.csInf_eq ⟨⟨o, fun r => ?_⟩, fun p ⟨a, b⟩ => orderOf_le_of_pow_eq_one a ?_⟩)
  · simpa [q] using congr($(show M ^ (r + orderOf M) = M ^ r by simp [pow_add]) 0 1)
  · have := b 0
    have := b 1
    simp_all [Matrix.one_fin_two, add_comm]

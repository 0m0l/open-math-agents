import OMAStatements.S_arxiv_2308_00226

open OMA.S_arxiv_2308_00226 Finset

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00226.main := by
  classical
  intro n T ht v hv π
  let F (a b c : Fin 3) := ∑ i, ∑ k, ∑ j, T j i k * v a j i * v b j k * v c i k
  have tik (j i k : Fin n) : T j i k = T j k i := by
    simpa [Equiv.swap_apply_def] using (ht (Equiv.swap 1 2) ![j,i,k]).symm
  have tjk (j i k : Fin n) : T j i k = T k i j := by
    simpa [Equiv.swap_apply_def] using (ht (Equiv.swap 0 2) ![j,i,k]).symm
  have eval (a b c : Fin 3) : OMA.S_arxiv_2308_00226.expect n (fun i k => act2 T (v a) (v b) i k * v c i k) =
      (1/(n:ℝ)^2) * ((1/2)*(F a b c + F a b c)) := by
    unfold OMA.S_arxiv_2308_00226.expect act2
    congr 1
    simp_rw [mul_assoc (1/2:ℝ),add_mul,Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib]
    unfold F
    congr 2
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro i _
    rw [hv c k i]
  have s01 (a b c : Fin 3) : F a b c = F b a c := by
    unfold F
    conv_lhs => rw [Finset.sum_comm]
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [tik j i k,hv c i k]; ring
  have s02 (a b c : Fin 3) : F a b c = F c b a := by
    unfold F
    apply sum_congr rfl; intro i _
    conv_lhs => rw [Finset.sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    rw [tjk j i k,hv a j i,hv b j k,hv c i k]; ring
  rw [eval,eval]
  suffices F 0 1 2 = F (π 0) (π 1) (π 2) by rw [this]
  have permute (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      F 0 1 2 = F i j k := by
    have rot := (s01 0 1 2).trans (s02 1 0 2)
    have rot' := (s02 0 1 2).trans (s01 2 1 0)
    have s12 := rot.trans (s01 2 0 1)
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim |
        rfl | exact rot | exact rot' | exact s12 | exact s01 _ _ _ | exact s02 _ _ _
  exact permute _ _ _ (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))

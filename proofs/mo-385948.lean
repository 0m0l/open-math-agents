import OMAStatements.S_mo_385948
open OMA.S_mo_385948 Finset

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  classical
  intro p n _ _ A B _ _
  refine ⟨fun h s => ?_, fun h l m => ?_⟩
  · convert h (fun j => if j ∈ s then 1 else 0) (fun j => if j ∈ s then 0 else 1) using 2
    ext i j
    by_cases hj : j ∈ s <;> simp [Matrix.mul_diagonal, mixedColumns, hj]
  · have P (s : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : (∏ j, mixedColumns A B s (σ j) j) =
        (∏ j ∈ s, A (σ j) j) * ∏ j ∈ univ \ s, B (σ j) j := by
      rw [← prod_inter_mul_prod_sdiff univ s, univ_inter]
      congr 1 <;> exact prod_congr rfl fun j hj => by simp_all [mixedColumns]
    simp only [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal]
    simp_rw [prod_add, prod_mul_distrib]
    rw [sum_comm]
    refine sum_eq_zero fun s _ => ?_
    calc
      _ = (mixedColumns A B s).permanent * ((∏ j ∈ s, l j) * ∏ j ∈ univ \ s, m j) := by
        rw [Matrix.permanent, sum_mul]
        exact sum_congr rfl fun σ _ => by rw [P]; ring
      _ = 0 := by rw [h, zero_mul]

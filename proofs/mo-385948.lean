import OMAStatements.S_mo_385948
open OMA.S_mo_385948 Finset

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  classical
  intro p n _ _ A B _ _
  constructor
  · intro h s
    let l : Fin n → ZMod p := fun j => if j ∈ s then 1 else 0
    let m : Fin n → ZMod p := fun j => if j ∈ s then 0 else 1
    have e : A * Matrix.diagonal l + B * Matrix.diagonal m = mixedColumns A B s := by
      ext i j
      by_cases hj : j ∈ s <;> simp [Matrix.mul_diagonal, mixedColumns, l, m, hj]
    simpa [e] using h l m
  · intro h l m
    have prodMixed (s : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
        (∏ j, mixedColumns A B s (σ j) j) =
        (∏ j ∈ s, A (σ j) j) * ∏ j ∈ univ \ s, B (σ j) j := by
      rw [← prod_inter_mul_prod_sdiff univ s, univ_inter]
      congr 1
      · exact prod_congr rfl fun j hj => if_pos hj
      · exact prod_congr rfl fun j hj => if_neg (mem_sdiff.mp hj).2
    simp only [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal]
    simp_rw [Finset.prod_add, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    calc
      _ = (mixedColumns A B s).permanent *
          ((∏ j ∈ s, l j) * ∏ j ∈ univ \ s, m j) := by
        rw [Matrix.permanent, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro σ _
        rw [prodMixed]
        ring
      _ = 0 := by rw [h, zero_mul]

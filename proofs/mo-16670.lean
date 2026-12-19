import OMAStatements.S_mo_16670

open OMA.S_mo_16670 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16670.main) := by
  let A (m : ℕ) : NatMatrix 2 := !![1, m; 0, 0]
  let x : Fin 2 → ℝ := ![1, 0]
  have hA (m : ℕ) : probabilityPerron (A m) 1 x := by
    refine ⟨by simp [x, Fin.forall_fin_two], by simp [x, Fin.sum_univ_two], ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro z hz
      simp [A, Matrix.det_fin_two] at hz
      rcases hz with hz | rfl
      · simp [sub_eq_zero.mp hz]
      · simp
  intro h
  refine (Set.infinite_range_of_injective (f := fun m => (⟨2, A m⟩ : Σ n, NatMatrix n)) ?_)
    ((h 2 (A 0) 1 x (hA 0)).subset (Set.range_subset_iff.2 fun m => ⟨x, hA m, rfl⟩))
  intro m n e
  exact congrArg (fun M : NatMatrix 2 => M 0 1) (eq_of_heq (Sigma.mk.inj_iff.1 e).2)

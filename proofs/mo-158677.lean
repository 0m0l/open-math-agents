import OMAStatements.S_mo_158677

theorem OMA.solution : type_of% @OMA.S_mo_158677.main := by
  intro k _ _ p _ _ f
  constructor
  · intro hf
    let e : Fin 2 → k := ![1, 0]
    refine ⟨MvPolynomial.eval e f, ?_⟩
    -- Evaluations on a product of infinite subsets determine the polynomial.
    refine MvPolynomial.funext_set (fun _ => ({0} : Set k)ᶜ)
      (fun _ => (Set.finite_singleton 0).infinite_compl) ?_
    intro v hv
    have hv0 : v 0 ≠ 0 := by
      simpa using hv 0 (Set.mem_univ _)
    let A : Matrix (Fin 2) (Fin 2) k := !![v 0, 0; v 1, (v 0)⁻¹]
    have hdet : A.det = 1 := by
      simp [A, Matrix.det_fin_two, hv0]
    have he : A.mulVec e = v := by
      ext i
      fin_cases i <;> simp [A, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simpa [he] using hf A hdet e
  · rintro ⟨c, rfl⟩ A _ v
    simp

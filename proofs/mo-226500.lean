import OMAStatements.S_mo_226500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226500.main) := by
  rintro ⟨q, hq⟩
  let a : Fin 4 → ℤ := ![-1, 1, 1, 1]
  have h := hq a
  have hprod : (∏ i, (a i : ℝ)) = -1 := by
    norm_num [Fin.prod_univ_succ, a]
  rw [hprod] at h
  linarith [sq_nonneg (q (fun i => (a i : ℝ)))]

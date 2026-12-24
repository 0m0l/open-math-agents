import OMAStatements.S_mo_271075

theorem OMA.solution : type_of% @OMA.S_mo_271075.main := by
  intro k A _ _ _ F hmono h1 hmul
  let R : Subalgebra k (Polynomial A) := {
    carrier := {p : Polynomial A | ∀ n : ℕ, p.coeff n ∈ F n}
    add_mem' := by
      intro p q hp hq n
      rw [Polynomial.coeff_add]
      exact (F n).add_mem (hp n) (hq n)
    mul_mem' := by
      intro p q hp hq n
      rw [Polynomial.coeff_mul]
      apply (F n).sum_mem
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [← hx]
      exact hmul x.1 x.2 _ (hp x.1) _ (hq x.2)
    algebraMap_mem' := by
      intro c n
      rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
      split_ifs with hn
      · subst n
        rw [Algebra.algebraMap_eq_smul_one]
        exact (F 0).smul_mem c h1
      · exact (F n).zero_mem
  }
  refine ⟨R, fun _ => Iff.rfl, ?_, ?_⟩
  · intro n
    rw [Polynomial.coeff_X]
    split_ifs with hn
    · subst n
      exact hmono (Nat.zero_le 1) h1
    · exact (F n).zero_mem
  · intro n a ha
    refine ⟨Polynomial.monomial n a, ?_, ?_⟩
    · intro m
      rw [Polynomial.coeff_monomial]
      split_ifs with hm
      · subst m
        exact ha
      · exact (F m).zero_mem
    · simp [Polynomial.eval_monomial]

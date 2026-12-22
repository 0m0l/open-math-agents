import OMAStatements.S_mo_271075

theorem OMA.solution : type_of% @OMA.S_mo_271075.main := by
  intro k A _ _ _ F hmono h1 hmul
  let R : Subalgebra k (Polynomial A) :=
    { carrier := {p : Polynomial A | ∀ n : ℕ, p.coeff n ∈ F n}
      mul_mem' := fun {p q} hp hq n => by
        rw [Polynomial.coeff_mul]
        refine Submodule.sum_mem (F n) fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        rw [← hij]
        exact hmul ij.1 ij.2 _ (hp ij.1) _ (hq ij.2)
      add_mem' := fun {p q} hp hq n => by
        rw [Polynomial.coeff_add]
        exact (F n).add_mem (hp n) (hq n)
      algebraMap_mem' := fun c n => by
        change (Polynomial.C (algebraMap k A c)).coeff n ∈ F n
        cases n with
        | zero =>
          rw [Polynomial.coeff_C_zero, Algebra.algebraMap_eq_smul_one]
          exact (F 0).smul_mem c h1
        | succ n =>
          rw [Polynomial.coeff_C_succ]
          exact (F (n + 1)).zero_mem }
  refine ⟨R, fun _ => Iff.rfl, ?_, ?_⟩
  · intro n
    rw [Polynomial.coeff_X]
    split_ifs with hn
    · subst hn
      exact hmono (Nat.zero_le 1) h1
    · exact (F n).zero_mem
  · intro n a ha
    refine ⟨Polynomial.monomial n a, ?_, ?_⟩
    · intro m
      rw [Polynomial.coeff_monomial]
      split_ifs with hnm
      · subst hnm; exact ha
      · exact (F m).zero_mem
    · simp

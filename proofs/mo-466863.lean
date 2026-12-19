import OMAStatements.S_mo_466863

open OMA.S_mo_466863

open scoped Matrix.Norms.Operator

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466863.main) := by
  intro h
  let A : Fin 1 → Mat 1 := fun _ => 1
  have hn : ∀ j, Nonresonant (A j) := by
    intro j
    simp [A, Nonresonant, spectrum.one_eq]
    intro k hk
    exact_mod_cast hk.symm
  have he : localExponential (1 : Mat 1) = 1 := by
    unfold localExponential
    rw [← Algebra.algebraMap_eq_smul_one]
    have hp := NormedSpace.map_exp (algebraMap ℂ (Mat 1)) (continuous_algebraMap _ _)
      (2 * (Real.pi : ℂ) * Complex.I)
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I, map_one] at hp
    exact hp.symm
  have hm : MultiplicativeTuples A := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro j
      exact ⟨1, by simp [A, he, conjugate]⟩
    · simp [List.ofFn_succ]
  obtain ⟨e⟩ := h 1 1 Nat.one_pos Nat.one_pos A hn
  have ha : AdditiveSpace A := e.symm (Quot.mk _ hm)
  refine Quot.inductionOn ha ?_
  rintro ⟨B, horb, hsum⟩
  obtain ⟨g, hg⟩ := horb 0
  have hb : B 0 = 1 := by
    rw [← hg]
    exact (congrArg (· * (↑g⁻¹ : Mat 1)) (mul_one (g : Mat 1))).trans g.val_inv
  rw [Fin.sum_univ_one, hb] at hsum
  exact one_ne_zero hsum

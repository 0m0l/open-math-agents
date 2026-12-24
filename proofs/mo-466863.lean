import OMAStatements.S_mo_466863
/-- For n = m = 1 and A = 1, the additive space is empty (trace forces B = 1 ≠ 0) while exp(2πi) = 1 makes the multiplicative space nonempty. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466863.main) := by
  intro h
  have hexp : OMA.S_mo_466863.localExponential (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    unfold OMA.S_mo_466863.localExponential
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def]
    simp only [← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]
    exact Matrix.diagonal_one
  obtain ⟨e⟩ := h 1 1 one_pos one_pos (fun _ => 1) (by
    intro j a ha b hb k hk
    rw [spectrum.one_eq] at ha hb
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    exact_mod_cast hk.symm.trans (sub_self _))
  have hM : OMA.S_mo_466863.MultiplicativeSpace
      (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    Quot.mk _ ⟨fun _ => 1, fun _ => ⟨1, by
      simp [OMA.S_mo_466863.conjugate, hexp]⟩, by simp⟩
  refine Quot.inductionOn (e.symm hM) (fun B => ?_)
  obtain ⟨B, hB, hs⟩ := B
  obtain ⟨g, hg⟩ := hB 0
  simp only [OMA.S_mo_466863.conjugate, mul_one, Units.mul_inv] at hg
  simp only [Fin.sum_univ_one, ← hg] at hs
  exact one_ne_zero hs

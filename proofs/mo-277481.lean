import OMAStatements.S_mo_277481

open MvPolynomial

lemma OMA.S_mo_277481.td_P : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := by
  rw [totalDegree_X_pow]

lemma OMA.S_mo_277481.td_Q : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := by
  have h : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul, one_mul]
  rw [h, totalDegree_monomial _ one_ne_zero]
  simp [Finsupp.sum_add_index']

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277481.main) := by
  intro h
  have hev : ∀ p : ℝ × ℝ, OMA.S_mo_277481.ev (X 0 ^ 2) p = p.1 ^ 2 ∧
      OMA.S_mo_277481.ev (X 0 * X 1) p = p.1 * p.2 := by
    intro p; simp [OMA.S_mo_277481.ev]
  have hc := (h (X 0 ^ 2) (X 0 * X 1) OMA.S_mo_277481.td_P OMA.S_mo_277481.td_Q
    (by simp [OMA.S_mo_277481.ev]) (by simp [OMA.S_mo_277481.ev])).mpr (by
      intro p hp
      exact absurd (by rw [(hev p).1, (hev p).2]; ring) hp)
  obtain ⟨ε, hε, hcen⟩ := hc
  have hp0 : ((0 : ℝ), ε / 2) ≠ 0 := by
    intro h0
    have := congrArg Prod.snd h0
    simp at this
    linarith
  have hlt : ((0 : ℝ), ε / 2).1 ^ 2 + ((0 : ℝ), ε / 2).2 ^ 2 < ε ^ 2 := by
    simp; nlinarith
  apply (hcen _ hp0 hlt).1
  rw [(hev _).1, (hev _).2]
  simp

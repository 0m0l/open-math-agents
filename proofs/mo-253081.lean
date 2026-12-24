import OMAStatements.S_mo_253081

open OMA.S_mo_253081

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253081.main) := by
  intro h
  let p : Affine4 := ![1, 1, 1, 0]
  have h₁ : Semistable character p := by
    refine ⟨1, by decide, MvPolynomial.X 0, ?_, ?_⟩
    · simp [p]
    · intro g q
      simp [act, torusCoords, character]
  have h₂ : Semistable oppositeCharacter p := by
    refine ⟨1, by decide, MvPolynomial.X 1, ?_, ?_⟩
    · simp [p]
    · intro g q
      simp [act, torusCoords, oppositeCharacter, character]
  obtain ⟨I, hI⟩ := h p h₁ h₂
  let c : ℂ → Affine4 := fun t => ![1, 1, t, 0]
  have hc : Continuous c := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [c] <;> fun_prop
  have hmem : ∀ t : ℂ, t ≠ 0 → c t ∈ MvPolynomial.zeroLocus ℂ I := by
    intro t ht
    rw [← hI]
    refine ⟨(1, Units.mk0 t ht), ?_⟩
    funext i
    fin_cases i <;> simp [act, torusCoords, p, c]
  have hzero : c 0 ∈ MvPolynomial.zeroLocus ℂ I := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    change MvPolynomial.eval (c 0) f = 0
    have heq : (fun t : ℂ => MvPolynomial.eval (c t) f) = fun _ => 0 := by
      apply Continuous.ext_on (dense_compl_singleton (0 : ℂ))
        ((MvPolynomial.continuous_eval f).comp hc) continuous_const
      intro t ht
      exact (MvPolynomial.mem_zeroLocus_iff.mp
        (hmem t (by simpa using ht))) f hf
    exact congrFun heq 0
  rw [← hI] at hzero
  obtain ⟨g, hg⟩ := hzero
  have he := congrFun hg (2 : Fin 4)
  have hn : (g.2 : ℂ) = 0 := by
    simpa [act, torusCoords, p, c] using he
  exact g.2.ne_zero hn

import OMAStatements.S_mo_109521

open Cardinal MvPolynomial

private theorem independent_pair : ∃ x y : ℝ, AlgebraicIndependent ℚ ![x, y] := by
  classical
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have hinf : Infinite ι := by
    refine not_finite_iff_infinite.mp ?_
    intro hfin
    let : Finite ι := hfin
    let K := Algebra.adjoin ℚ (Set.range v)
    let : Algebra.IsAlgebraic K ℝ := hv.isAlgebraic
    have hK : #K ≤ ℵ₀ :=
      (Algebra.cardinalMk_adjoin_le ℚ (Set.range v)).trans
        (sup_le (sup_le (mk_le_aleph0) (mk_le_aleph0)) le_rfl)
    have hR : #ℝ ≤ ℵ₀ :=
      (Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans (max_le hK le_rfl)
    rw [mk_real] at hR
    exact (not_le_of_gt aleph0_lt_continuum) hR
  let : Infinite ι := hinf
  let i : ι := Classical.choice inferInstance
  obtain ⟨j, hj⟩ := exists_ne i
  let f : Fin 2 → ι := ![i, j]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  refine ⟨v i, v j, ?_⟩
  convert hv.1.comp f hf using 1
  funext k
  fin_cases k <;> rfl

private theorem independent_add {x y : ℝ} (h : AlgebraicIndependent ℚ ![x, y]) :
    AlgebraicIndependent ℚ ![x, x + y] := by
  let f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    aeval ![X 0, X 0 + X 1]
  let g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    aeval ![X 0, X 1 - X 0]
  have hgf : g.comp f = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f, g]
  have hf : Function.Injective f := by
    apply Function.LeftInverse.injective (g := g)
    intro p
    exact DFunLike.congr_fun hgf p
  have heval : aeval ![x, x + y] = (aeval ![x, y]).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f]
  rw [algebraicIndependent_iff_injective_aeval, heval]
  exact (algebraicIndependent_iff_injective_aeval.mp h).comp hf

theorem OMA.solution : type_of% @OMA.S_mo_109521.main := by
  obtain ⟨x, y, hxy⟩ := independent_pair
  have hxz := independent_add hxy
  have hyx : AlgebraicIndependent ℚ ![y, x] := by
    convert hxy.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective using 1
    funext i
    fin_cases i <;> rfl
  have hyz : AlgebraicIndependent ℚ ![y, x + y] := by simpa [add_comm y x] using independent_add hyx
  refine ⟨x, y, x + y, hxy.transcendental 0, hxy.transcendental 1, hxz.transcendental 1,
    hxy, hxz, hyz, ?_⟩
  intro h
  let p : MvPolynomial (Fin 3) ℚ := X 0 + X 1 - X 2
  have hp : p = 0 := algebraicIndependent_iff.mp h p (by simp [p])
  have hc := congrArg (eval (![1, 0, 0] : Fin 3 → ℚ)) hp
  have h2 : (![1, 0, 0] : Fin 3 → ℚ) 2 = 0 := rfl
  norm_num [p, h2] at hc

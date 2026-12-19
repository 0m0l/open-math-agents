import OMAStatements.S_mo_338291

open Polynomial OMA.S_mo_338291
noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_338291.main := by
  let u := AdjoinRoot.root firstPolynomial
  let v := AdjoinRoot.root secondPolynomial
  have hu : u ^ 3 - u + 1 = 0 := calc
    _ = aeval u (X ^ 3 - X + 1 : Polynomial ℤ) := by
      simp only [map_add, map_sub, map_pow, aeval_X, map_one]
    _ = 0 := by change aeval u firstPolynomial = 0; simp [u]
  have hv : v ^ 3 - 2 * v ^ 2 + 3 * v - 1 = 0 := calc
    _ = aeval v (X ^ 3 - 2 * X ^ 2 + 3 * X - 1 : Polynomial ℤ) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
    _ = 0 := by change aeval v secondPolynomial = 0; simp [v]
  have h₁ : aeval (2 * v - v ^ 2 - 2) firstPolynomial = 0 := by
    simp only [firstPolynomial, map_add, map_sub, map_pow, aeval_X, map_one]
    linear_combination (-v ^ 3 + 4 * v ^ 2 - 7 * v + 5) * hv
  have h₂ : aeval (u ^ 2 + u) secondPolynomial = 0 := by
    simp only [secondPolynomial, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
    linear_combination (u ^ 3 + 3 * u ^ 2 + 2 * u - 1) * hu
  let forward := AdjoinRoot.liftAlgHom firstPolynomial (Algebra.ofId ℤ _) (2 * v - v ^ 2 - 2) (by exact h₁)
  let backward := AdjoinRoot.liftAlgHom secondPolynomial (Algebra.ofId ℤ _) (u ^ 2 + u) (by exact h₂)
  have hf : forward u = 2 * v - v ^ 2 - 2 := by
    exact AdjoinRoot.liftAlgHom_root firstPolynomial _ _ _
  have hb : backward v = u ^ 2 + u := by
    exact AdjoinRoot.liftAlgHom_root secondPolynomial _ _ _
  refine ⟨⟨AlgEquiv.ofAlgHom forward backward ?_ ?_⟩, ?_⟩
  · apply AdjoinRoot.algHom_ext
    change forward (backward v) = v
    rw [hb, map_add, map_pow, hf]
    linear_combination (v - 2) * hv
  · apply AdjoinRoot.algHom_ext
    change backward (forward u) = u
    rw [hf, map_sub, map_sub, map_mul, map_pow, map_ofNat, hb]
    linear_combination (-u - 2) * hu
  · norm_num [leftCurve, rightCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

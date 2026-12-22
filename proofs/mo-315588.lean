import OMAStatements.S_mo_315588

open OMA.S_mo_315588

private theorem analyticAt_coordinate (i : Fin 4) (q : Fin 4 → ℂ) :
    AnalyticAt ℂ (fun p : Fin 4 → ℂ => p i) q :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt q

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315588.main) := by
  intro h
  apply h
  refine ⟨Set.univ, Filter.univ_mem, fun p => p 1 ^ 2 - p 0 * p 2,
    fun p => p 2 ^ 3 - 2 * p 1 * p 2 * p 3 + p 0 * p 3 ^ 2, ?_, ?_, ?_⟩
  · intro q _
    exact ((analyticAt_coordinate 1 q).pow 2).sub
      ((analyticAt_coordinate 0 q).mul (analyticAt_coordinate 2 q))
  · intro q _
    have hp (i : Fin 4) := analyticAt_coordinate i q
    exact (((hp 2).pow 3).sub
      (((analyticAt_const.mul (hp 1)).mul (hp 2)).mul (hp 3))).add
      ((hp 0).mul ((hp 3).pow 2))
  · intro p _
    unfold wallSurface
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      constructor
      · linear_combination -h₁
      · linear_combination p 3 * h₂ - p 2 * h₃
    · rintro ⟨h₁, h₂⟩
      have e₂ : (p 0 * p 3 - p 1 * p 2) ^ 2 = 0 := by
        linear_combination p 0 * h₂ + p 2 ^ 2 * h₁
      have e₃ : (p 1 * p 3 - p 2 ^ 2) ^ 2 = 0 := by
        linear_combination p 2 * h₂ + p 3 ^ 2 * h₁
      exact ⟨by linear_combination -h₁, (pow_eq_zero_iff two_ne_zero).mp e₂,
        (pow_eq_zero_iff two_ne_zero).mp e₃⟩

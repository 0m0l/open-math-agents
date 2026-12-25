import OMAStatements.S_mo_50970

theorem OMA.solution : type_of% @OMA.S_mo_50970.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d u v p hd hp
    constructor
    · nlinarith [sq_nonneg v]
    · intro hv
      have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      nlinarith
  · intro d u₁ v₁ u₂ v₂
    ring
  · intro d u v T hd
    dsimp only
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hs2 : (⟨0, Real.sqrt (d : ℝ)⟩ : ℂ) ^ 2 = -(d : ℂ) := by
      apply Complex.ext <;> simp [sq, Real.mul_self_sqrt hd0]
    have hcalc :
        (1 - ((u : ℂ) + (v : ℂ) * ⟨0, Real.sqrt (d : ℝ)⟩) * (T : ℂ)) *
        (1 - ((u : ℂ) - (v : ℂ) * ⟨0, Real.sqrt (d : ℝ)⟩) * (T : ℂ)) =
        1 - 2 * (u : ℂ) * (T : ℂ) + ((u : ℂ) ^ 2 - (v : ℂ) ^ 2 * (⟨0, Real.sqrt (d : ℝ)⟩ : ℂ) ^ 2) * (T : ℂ) ^ 2 := by
      ring
    rw [hcalc, hs2]
    push_cast
    ring
  · intro α T
    apply Complex.ext <;> simp [sq, Complex.normSq_apply] <;> ring

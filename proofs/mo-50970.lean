import OMAStatements.S_mo_50970

open OMA.S_mo_50970

theorem OMA.solution : type_of% @OMA.S_mo_50970.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d u v p hd hp
    have hd' : 0 < d := by omega
    constructor
    · have hn := mul_nonneg hd'.le (sq_nonneg v)
      nlinarith only [hp, hn]
    · intro hv
      have hn := mul_pos hd' (sq_pos_of_ne_zero hv)
      nlinarith only [hp, hn]
  · intros
    ring
  · intro d u v T hd s π πb
    have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hs : s ^ 2 = -(d : ℂ) := by
      rw [pow_two]
      apply Complex.ext
      · change (0 : ℝ) * 0 - Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = _
        simp [← pow_two, Real.sq_sqrt hd']
      · change (0 : ℝ) * Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ) * 0 = _
        simp
    dsimp only [π, πb]
    push_cast
    calc
      _ = 1 - 2 * (u : ℂ) * (T : ℂ) +
          ((u : ℂ) ^ 2 - (v : ℂ) ^ 2 * s ^ 2) * (T : ℂ) ^ 2 := by ring
      _ = _ := by rw [hs]; ring
  · intro α T
    have hsum : α + starRingEnd ℂ α = (2 * α.re : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have hprod : α * starRingEnd ℂ α = (Complex.normSq α : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring
    calc
      _ = 1 - (α + starRingEnd ℂ α) * T + (α * starRingEnd ℂ α) * T ^ 2 := by ring
      _ = _ := by rw [hsum, hprod]

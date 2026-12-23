import OMAStatements.S_mo_137237
import Mathlib

open OMA.S_mo_137237

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137237.main) := by
  intro h
  have h1 := h 1 one_pos
  have hr : Real.sqrt ((1 : ℝ) ^ 2 + (Real.sqrt 3) ^ 2) = 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    rw [show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr2 : Real.sqrt ((2 * 1 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
    rw [show (2 * 1 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq : expAtOrigin (1, Real.sqrt 3) ∈ expAtOrigin '' {v : ℝ × ℝ | v.1 = 1} := ⟨_, rfl, rfl⟩
  rw [h1] at hq
  obtain ⟨-, -, hd⟩ := hq
  unfold hyperbolicDist expAtOrigin at hd
  simp only at hd
  rw [hr, hr2] at hd
  have hc : 1 < Real.cosh 2 := Real.one_lt_cosh.2 (by norm_num)
  have hcs : Real.cosh 2 ^ 2 = Real.sinh 2 ^ 2 + 1 := Real.cosh_sq 2
  have hlt : 1 * Real.cosh 2 - 0 * (Real.sinh 2 / 2 * 1) - 0 * (Real.sinh 2 / 2 * Real.sqrt 3) <
      Real.cosh 2 * Real.cosh 2 - Real.sinh 2 / 2 * (2 * 1) * (Real.sinh 2 / 2 * 1) -
        Real.sinh 2 / 2 * 0 * (Real.sinh 2 / 2 * Real.sqrt 3) := by
    nlinarith [sq_nonneg (Real.cosh 2 - 1)]
  have hpos1 : 0 < 1 * Real.cosh 2 - 0 * (Real.sinh 2 / 2 * 1) - 0 * (Real.sinh 2 / 2 * Real.sqrt 3) := by
    simp; linarith
  have := (Real.arcosh_lt_arcosh hpos1 (lt_trans hpos1 hlt)).2 hlt
  rw [hd] at this
  exact lt_irrefl _ this

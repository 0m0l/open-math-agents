import OMAStatements.S_mo_181283
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_181283.main := by
  intro a b c d x y hdet h
  rcases h with ⟨hT, hTx⟩
  dsimp [OMA.S_mo_181283.T, OMA.S_mo_181283.Tx] at hT hTx
  have hA : a * Real.cos y + b * Real.sin y = 0 := by
    have h1 : (a * Real.cos y + b * Real.sin y) * (Real.cos x ^ 2 + Real.sin x ^ 2)
        = ((a * Real.cos y + b * Real.sin y) * Real.cos x +
            (c * Real.cos y + d * Real.sin y) * Real.sin x) * Real.cos x -
          (-(a * Real.cos y + b * Real.sin y) * Real.sin x +
            (c * Real.cos y + d * Real.sin y) * Real.cos x) * Real.sin x := by
      ring
    rw [Real.cos_sq_add_sin_sq x, mul_one, hT, hTx] at h1
    simpa using h1
  have hB : c * Real.cos y + d * Real.sin y = 0 := by
    have h1 : (c * Real.cos y + d * Real.sin y) * (Real.sin x ^ 2 + Real.cos x ^ 2)
        = ((a * Real.cos y + b * Real.sin y) * Real.cos x +
            (c * Real.cos y + d * Real.sin y) * Real.sin x) * Real.sin x +
          (-(a * Real.cos y + b * Real.sin y) * Real.sin x +
            (c * Real.cos y + d * Real.sin y) * Real.cos x) * Real.cos x := by
      ring
    rw [Real.sin_sq_add_cos_sq x, mul_one, hT, hTx] at h1
    simpa using h1
  have hcos : Real.cos y = 0 := by
    have h : (a * d - b * c) * Real.cos y = 0 := by
      calc
        (a * d - b * c) * Real.cos y
            = d * (a * Real.cos y + b * Real.sin y) -
              b * (c * Real.cos y + d * Real.sin y) := by ring
        _ = 0 := by rw [hA, hB]; ring
    exact (mul_eq_zero.mp h).resolve_left hdet
  have hsin : Real.sin y = 0 := by
    have h : (a * d - b * c) * Real.sin y = 0 := by
      calc
        (a * d - b * c) * Real.sin y
            = a * (c * Real.cos y + d * Real.sin y) -
              c * (a * Real.cos y + b * Real.sin y) := by ring
        _ = 0 := by rw [hA, hB]; ring
    exact (mul_eq_zero.mp h).resolve_left hdet
  have hsq : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := Real.cos_sq_add_sin_sq y
  rw [hcos, hsin] at hsq
  norm_num at hsq

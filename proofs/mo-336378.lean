import OMAStatements.S_mo_336378
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  obtain ⟨N, hN⟩ := hweak (ε^2/(M+1)) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  have a := hN i j hi hj
  have b : dh i j ^ 2 < ε^2 := by
    calc dh i j ^ 2 ≤ d₀ i j * d₁ i j := hint i j
      _ ≤ d₀ i j * M := mul_le_mul_of_nonneg_left (h₁ i j) (h₀ i j)
      _ ≤ d₀ i j * (M+1) := by nlinarith [h₀ i j]
      _ < ε^2/(M+1) * (M+1) := by apply mul_lt_mul_of_pos_right a; linarith
      _ = ε^2 := by field_simp
  exact lt_of_pow_lt_pow_left₀ 2 hε.le b

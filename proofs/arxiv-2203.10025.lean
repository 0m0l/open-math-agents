import OMAStatements.S_arxiv_2203_10025
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  have hX : 0 < 1 + a * u := by positivity
  have hY : 0 < 1 + (1 + u) * a := by positivity
  have e : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) =
      (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.rpow_sub_one hY.ne', Real.div_rpow hY.le hX.le]
    have : (1 + a * u) ^ k ≠ 0 := (Real.rpow_pos_of_pos hX k).ne'
    field_simp
  rw [e]
  have hq : 0 ≤ (1 + u) / (1 + (1 + u) * a) := by positivity
  constructor
  · have h1 : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k :=
      Real.one_le_rpow (by rw [le_div_iff₀ hX]; nlinarith) hk
    have h2 : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
      rw [div_le_div_iff₀ (by linarith) hY]; nlinarith
    calc 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := h2
      _ = (1 + u) / (1 + (1 + u) * a) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hq
  · have h1 : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k :=
      Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hX]; nlinarith [mul_nonneg ha.le hu]) hk
    have h2 : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
      rw [div_le_div_iff₀ hY ha]; nlinarith
    calc (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k
        ≤ 1 / a * (1 + a) ^ k := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (1 + a) ^ k / a := by ring

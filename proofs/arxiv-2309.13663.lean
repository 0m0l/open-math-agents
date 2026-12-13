import OMAStatements.S_arxiv_2309_13663
import Mathlib

-- Disproof: at δ = 1, T = 2 the function is (7 - 6/z - z^2)/3 ≤ 1 on (1, 2), since
-- z^3 - 4z + 6 > 0 there, while the asserted value 7/3 - 3^(2/3)/3 exceeds 4/3
-- (3^(2/3) < 3). The correct supremum is S/3 - (δT(T+δ)/2)^(2/3): at the critical point
-- δT(δ+T)/z = 2z^2, so f = (S - 3z^2)/3.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_13663.main) := by
  intro h
  have h12 := h 1 2 one_pos one_lt_two
  set F : ℝ → ℝ := fun z : ℝ =>
    (1 / 3) * ((2 : ℝ) ^ 2 + 2 * 1 + 1 ^ 2 - 1 * 2 * (1 + 2) / z - z ^ 2) with hF
  have hne : (F '' Set.Ioo (1 : ℝ) 2).Nonempty :=
    ⟨F (3 / 2), Set.mem_image_of_mem _ ⟨by norm_num, by norm_num⟩⟩
  have hle : sSup (F '' Set.Ioo (1 : ℝ) 2) ≤ 1 := by
    apply csSup_le hne
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 < z := by linarith [hz.1]
    have key : 1 * 2 * (1 + 2) / z = 6 / z := by norm_num
    simp only [hF, key]
    have h6 : 4 - z ^ 2 ≤ 6 / z := by
      rw [le_div_iff₀ hz0]
      nlinarith [sq_nonneg (z - 1), hz.1, hz.2, mul_pos hz0 hz0]
    nlinarith [h6]
  have hpow : ((1 : ℝ) * 2 * (2 + 1) / 2) ^ ((2 : ℝ) / 3) < 3 := by
    have h3 : ((1 : ℝ) * 2 * (2 + 1) / 2) = 3 := by norm_num
    rw [h3]
    calc (3 : ℝ) ^ ((2 : ℝ) / 3) < (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 3 := Real.rpow_one 3
  rw [h12] at hle
  nlinarith [hle, hpow]

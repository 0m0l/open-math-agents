import OMAStatements.S_arxiv_2203_10025

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  set A := 1 + a * u with hA
  set B := 1 + (1 + u) * a with hB
  have hA1 : 1 ≤ A := by nlinarith
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by nlinarith
  have hAB : A ≤ B := by nlinarith
  have hM : (1 + u) / A ^ k * B ^ (k - 1) = (1 + u) / B * (B / A) ^ k := by
    rw [Real.rpow_sub_one hBpos.ne', Real.div_rpow hBpos.le hApos.le]
    field_simp
  rw [hM]
  have hBA1 : 1 ≤ B / A := by rw [le_div_iff₀ hApos]; linarith
  have hBA2 : B / A ≤ 1 + a := by
    rw [div_le_iff₀ hApos]; nlinarith
  have hl : 1 / (1 + a) ≤ (1 + u) / B := by
    rw [div_le_div_iff₀ (by linarith) hBpos]; nlinarith
  have hr : (1 + u) / B ≤ 1 / a := by
    rw [div_le_div_iff₀ hBpos ha]; nlinarith
  have hpow1 : 1 ≤ (B / A) ^ k := Real.one_le_rpow hBA1 hk
  have hpow2 : (B / A) ^ k ≤ (1 + a) ^ k := Real.rpow_le_rpow (by linarith) hBA2 hk
  have hnn : 0 ≤ (1 + u) / B := by positivity
  constructor
  · calc 1 / (1 + a) ≤ (1 + u) / B := hl
      _ = (1 + u) / B * 1 := (mul_one _).symm
      _ ≤ (1 + u) / B * (B / A) ^ k := mul_le_mul_of_nonneg_left hpow1 hnn
  · calc (1 + u) / B * (B / A) ^ k ≤ 1 / a * (1 + a) ^ k :=
          mul_le_mul hr hpow2 (by positivity) (by positivity)
      _ = (1 + a) ^ k / a := by ring

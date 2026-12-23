import OMAStatements.S_mo_23252

open OMA.S_mo_23252

theorem OMA.solution : type_of% @OMA.S_mo_23252.main := by
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : (7 / 5 : ℝ) < Real.sqrt 2 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 7 / 5 + Real.sqrt 2 by positivity)]
  have hhi : Real.sqrt 2 < (3 / 2 : ℝ) := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ Real.sqrt 2 + 3 / 2 by positivity)]
  have hb1 : 0 < Real.sqrt 2 / 5 := by linarith
  have hb2 : 0 < Real.sqrt 2 / 8 := by linarith
  have ha : 0 < Real.sqrt 2 - 1 := by linarith
  have hf1 : ⌊(1 / 2 : ℝ) / (Real.sqrt 2 / 5)⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor
    · apply (le_div_iff₀ hb1).mpr
      linarith
    · apply (div_lt_iff₀ hb1).mpr
      linarith
  have hf2 : ⌊(1 / 2 : ℝ) / (Real.sqrt 2 / 8)⌋ = 2 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor
    · apply (le_div_iff₀ hb2).mpr
      linarith
    · apply (div_lt_iff₀ hb2).mpr
      linarith
  have hp : ⌊Real.sqrt 2 - 1⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    norm_num <;> (try constructor) <;> linarith
  have hP : ⌊Real.sqrt 2 - 1 - (1 / 8 : ℝ)⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    norm_num <;> (try constructor) <;> linarith
  have hc : ⌊(1 - (Real.sqrt 2 - 1 - (1 / 8 : ℝ))) / (Real.sqrt 2 - 1)⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor
    · apply (le_div_iff₀ ha).mpr
      linarith
    · apply (div_lt_iff₀ ha).mpr
      linarith
  dsimp only
  simp only [dividedSuccessor, hf1, hf2, casselsFirst, casselsSecond, hp, hP]
  norm_num [IsDivided, initialCell, OMA.S_mo_23252.translate, horizontalCoordinate, verticalCoordinate,
    Cell.hasVertex, approximationError, hc]
  try norm_num [OMA.S_mo_23252.translate, hc]
  repeat' constructor
  all_goals try norm_num [OMA.S_mo_23252.translate, hc]
  all_goals first | linarith | (rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)

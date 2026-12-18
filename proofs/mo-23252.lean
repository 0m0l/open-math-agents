import OMAStatements.S_mo_23252

open OMA.S_mo_23252

theorem OMA.solution : type_of% @OMA.S_mo_23252.main := by
  have sqrtNonneg := Real.sqrt_nonneg (2 : ℝ)
  have sqrtSq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have sqrtLower : (7 : ℝ) / 5 < Real.sqrt 2 := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (7 : ℝ) / 5 + Real.sqrt 2 by positivity)
    nlinarith
  have sqrtUpper : Real.sqrt 2 < (3 : ℝ) / 2 := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.sqrt 2 + (3 : ℝ) / 2 by positivity)
    nlinarith
  let α := Real.sqrt 2 - 1
  let β : ℝ := 1 / 8
  let b₁ := Real.sqrt 2 / 5
  let b₂ := Real.sqrt 2 / 8
  have αLower : (2 : ℝ) / 5 < α := by dsimp [α]; linarith
  have αUpper : α < (1 : ℝ) / 2 := by dsimp [α]; linarith
  have b₁Lower : (7 : ℝ) / 25 < b₁ := by dsimp [b₁]; linarith
  have b₁Upper : b₁ < (3 : ℝ) / 10 := by dsimp [b₁]; linarith
  have b₂Lower : (7 : ℝ) / 40 < b₂ := by dsimp [b₂]; linarith
  have b₂Upper : b₂ < (3 : ℝ) / 16 := by dsimp [b₂]; linarith
  have b₁Pos : 0 < b₁ := by linarith
  have b₂Pos : 0 < b₂ := by linarith
  have floor₁ : ⌊(1 / 2 : ℝ) / b₁⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact (le_div_iff₀ b₁Pos).mpr (by norm_num; linarith)
    · exact (div_lt_iff₀ b₁Pos).mpr (by norm_num; linarith)
  have floor₂ : ⌊(1 / 2 : ℝ) / b₂⌋ = 2 := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact (le_div_iff₀ b₂Pos).mpr (by norm_num; linarith)
    · exact (div_lt_iff₀ b₂Pos).mpr (by norm_num; linarith)
  have cell₁ : dividedSuccessor b₁ = ⟨(2, -2), (0, 1), (-1, 3)⟩ := by
    norm_num [dividedSuccessor, floor₁]
  have cell₂ : dividedSuccessor b₂ = ⟨(2, -3), (0, 1), (-1, 5)⟩ := by
    norm_num [dividedSuccessor, floor₂]
  have first : casselsFirst α β = (1, 0) := by
    have h : ⌊α - β⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      dsimp [β]
      constructor <;> norm_num <;> linarith
    simp [casselsFirst, h]
  have second : casselsSecond α β = (2, 1) := by
    have floorα : ⌊α⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      constructor <;> norm_num <;> linarith
    have αPos : 0 < α := by linarith
    have floorUpdate : ⌊(1 - (α - β)) / α⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      dsimp [β]
      constructor
      · exact (le_div_iff₀ αPos).mpr (by norm_num; linarith)
      · exact (div_lt_iff₀ αPos).mpr (by norm_num; linarith)
    simp only [casselsSecond, first, floorα, Int.cast_zero,
      sub_zero, floorUpdate, mul_zero, add_zero, zero_add] <;> rfl
  change 0 < α ∧ α < 1 ∧ 0 < β ∧ β < α ∧ 0 < b₁ ∧ 0 < b₂ ∧
    IsDivided (horizontalCoordinate b₁) (verticalCoordinate α β) initialCell ∧
    IsDivided (horizontalCoordinate b₂) (verticalCoordinate α β) initialCell ∧
    IsDivided (horizontalCoordinate b₁) (verticalCoordinate α β) (dividedSuccessor b₁) ∧
    IsDivided (horizontalCoordinate b₂) (verticalCoordinate α β) (dividedSuccessor b₂) ∧
    (dividedSuccessor b₁).hasVertex (2, -1) ∧
    ¬ (dividedSuccessor b₂).hasVertex (2, -1) ∧
    casselsFirst α β = (1, 0) ∧ casselsSecond α β = (2, 1) ∧ _
  refine ⟨by linarith, by linarith, by norm_num [β], by dsimp [β]; linarith,
    b₁Pos, b₂Pos, ?_, ?_, ?_, ?_, ?_, ?_, first, second, ?_⟩
  · norm_num [IsDivided, initialCell, OMA.S_mo_23252.translate, horizontalCoordinate,
      verticalCoordinate, β]
    repeat' apply And.intro
    all_goals linarith
  · norm_num [IsDivided, initialCell, OMA.S_mo_23252.translate, horizontalCoordinate,
      verticalCoordinate, β]
    repeat' apply And.intro
    all_goals linarith
  · norm_num [IsDivided, cell₁, OMA.S_mo_23252.translate, horizontalCoordinate,
      verticalCoordinate, β]
    repeat' apply And.intro
    all_goals linarith
  · norm_num [IsDivided, cell₂, OMA.S_mo_23252.translate, horizontalCoordinate,
      verticalCoordinate, β]
    repeat' apply And.intro
    all_goals linarith
  · norm_num [Cell.hasVertex, cell₁, OMA.S_mo_23252.translate]
  · norm_num [Cell.hasVertex, cell₂, OMA.S_mo_23252.translate]
  · rw [first]
    norm_num [approximationError, verticalCoordinate, β]
    rw [abs_of_neg (by linarith : (1 : ℝ) - Real.sqrt 2 + 1 / 8 < 0)]
    rw [abs_of_neg (by linarith : (-1 : ℝ) - (Real.sqrt 2 - 1) * 2 + 1 / 8 < 0)]
    linarith

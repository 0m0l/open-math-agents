import OMAStatements.S_mo_72835

-- Problem: mo-72835
-- Credit: @apullin
-- Source context: MathOverflow 72835 (elementary Newton-polygon chord and slope inequalities over ℝ)

theorem OMA.solution : type_of% @OMA.S_mo_72835.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p e e₁ hp yChord
    have hp1 : 0 < p - 1 := by linarith
    have hp_plus : 0 < p + 1 := by linarith
    have hp2_1 : 0 < p ^ 2 - 1 := by nlinarith
    have hy : yChord = e * p / (p + 1) := by
      dsimp [yChord]
      field_simp [hp1.ne', hp_plus.ne', hp2_1.ne']
      ring
    rw [hy, div_le_iff₀ hp_plus, lt_div_iff₀ hp_plus]
    constructor <;> constructor <;> intro h <;> linarith
  · intro p e e₁ hp hlt
    have hp1 : 0 < p - 1 := by linarith
    have hp2_1 : 0 < p ^ 2 - 1 := by nlinarith
    have hp2_p : 0 < p ^ 2 - p := by nlinarith
    have h1 : (e₁ - e) / (p - 1) < -e / (p ^ 2 - 1) :=
      (div_lt_div_iff₀ hp1 hp2_1).mpr (by nlinarith)
    have h2 : -e / (p ^ 2 - 1) < -e₁ / (p ^ 2 - p) :=
      (div_lt_div_iff₀ hp2_1 hp2_p).mpr (by nlinarith)
    exact ⟨h1, h2, h1.trans h2⟩
  · intro p e e₁ hp
    have hp1 : p - 1 ≠ 0 := by linarith
    have hp2_1 : p ^ 2 - 1 ≠ 0 := by nlinarith
    have hp2_p : p ^ 2 - p ≠ 0 := by nlinarith
    exact ⟨mul_div_cancel₀ e hp2_1, by rw [mul_div_cancel₀ _ hp1, mul_div_cancel₀ _ hp2_p]; ring⟩
  · intro p e₁ hp he₁
    have hp2_1 : 0 < p ^ 2 - 1 := by nlinarith
    exact ⟨by nlinarith, (div_lt_iff₀ hp2_1).mpr (by nlinarith)⟩

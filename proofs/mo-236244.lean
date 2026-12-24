import OMAStatements.S_mo_236244
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_236244.main := by
  intro q b _ hb
  simp only
  have hx : Int.fract (q : ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hf : (q : ℝ) - ⌊(q : ℝ)⌋ = Int.fract (q : ℝ) := rfl
  refine ⟨hf ▸ Real.hasSum_ofDigitsTerm_digits _ hb hx, fun N => ?_⟩
  have h1 := Real.le_sum_ofDigitsTerm_digits (b := b) hx N
  have h2 := Real.sum_ofDigitsTerm_digits_le (b := b) hx N
  have h3 := Int.self_sub_floor (q : ℝ)
  constructor <;> linarith

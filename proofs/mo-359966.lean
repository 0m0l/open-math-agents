import OMAStatements.S_mo_359966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359966.main := by
  let y₁ : ℝ → ℝ := fun r => r * Real.log r / 2
  let y₂ : ℝ → ℝ := fun r => 1 / r
  let p₁ : ℝ → ℝ := fun r => (Real.log r + 1) / 2
  let p₂ : ℝ → ℝ := fun r => -1 / r ^ 2
  let q₁ : ℝ → ℝ := fun r => 1 / (2 * r)
  let q₂ : ℝ → ℝ := fun r => 2 / r ^ 3
  refine ⟨y₁, y₂, p₁, p₂, q₁, q₂, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hy₁ : HasDerivAt y₁ (p₁ r) r := by
      dsimp [y₁, p₁]
      apply ((((hasDerivAt_id r).mul (Real.hasDerivAt_log hr0)).div_const 2)).congr_deriv
      simp [id, hr0]
    have hp₁ : HasDerivAt p₁ (q₁ r) r := by
      dsimp [p₁, q₁]
      apply ((Real.hasDerivAt_log hr0).add_const 1 |>.div_const 2).congr_deriv
      simp
      field_simp
    have hy₂ : HasDerivAt y₂ (p₂ r) r := by
      dsimp [y₂, p₂]
      apply (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr0 |>.congr_deriv
      simp [id]
    have hp₂ : HasDerivAt p₂ (q₂ r) r := by
      dsimp [p₂, q₂]
      apply (hasDerivAt_const r (-1 : ℝ)).div ((hasDerivAt_id r).pow 2)
        (pow_ne_zero 2 hr0) |>.congr_deriv
      simp [id] <;> field_simp [hr0] <;> ring
    refine ⟨hy₁, hp₁, hy₂, hp₂, ?_⟩
    constructor <;>
      dsimp [OMA.S_mo_359966.regularSingularSystem, y₁, y₂, p₁, p₂, q₁, q₂] <;>
      field_simp [hr0] <;> ring
  · intro M
    let t : ℝ := max M 0 + 1
    let r : ℝ := Real.exp (-2 * t)
    have ht : 0 < t := by
      dsimp [t]
      linarith [le_max_right M 0]
    have hr : 0 < r := by
      dsimp [r]
      exact Real.exp_pos _
    have hr1 : r < 1 := by
      dsimp [r]
      rw [Real.exp_lt_one_iff]
      linarith
    refine ⟨r, hr, hr1, ?_⟩
    dsimp [r, t, y₁]
    rw [Real.log_exp]
    have he : 0 < Real.exp (-2 * (max M 0 + 1)) := Real.exp_pos _
    have hn : Real.exp (-2 * (max M 0 + 1)) ≠ 0 := ne_of_gt he
    have hs : ((Real.exp (-2 * (max M 0 + 1)) *
        (-2 * (max M 0 + 1)) / 2) /
        Real.exp (-2 * (max M 0 + 1))) = -(max M 0 + 1) := by
      field_simp
    rw [hs]
    have harg : -(max M 0 + 1) ≤ 0 := by
      linarith [le_max_right M 0]
    rw [abs_of_nonpos harg]
    linarith [le_max_left M 0]

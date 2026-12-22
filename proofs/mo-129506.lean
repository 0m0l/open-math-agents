import OMAStatements.S_mo_129506
import Mathlib

/-!
A tail probability `x ↦ P (f (X t) > x)` is nonincreasing, but `g x = x ^ (-α) * log x` is not
on `(1, ∞)`. Let `s = 1 / (2 |α| + 1) > 0`, so `α s < 1 / 2`, and compare `x₁ = e ^ s` with
`x₂ = e ^ (2 s) > x₁`. With `E = e ^ (-α s) ≥ 1 - α s > 1 / 2` we get `g x₁ = E s` and
`g x₂ = 2 E² s > E s`, which contradicts `g x₂ ≤ g x₁`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_129506.main := by
  intro Ω _ P _ α X f T hT hall
  have hd : 2 * |α| + 1 ≠ 0 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (2 * |α| + 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hsd : s * (2 * |α| + 1) = 1 := by rw [hs, one_div, inv_mul_cancel₀ hd]
  have hαs : α * s < 1 / 2 := by
    have h1 : α * s ≤ |α| * s := mul_le_mul_of_nonneg_right (le_abs_self α) hs0.le
    linarith
  have ht : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have hx1 : 1 < Real.exp s := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hs0
  have hx2 : 1 < Real.exp (2 * s) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1 := hall (T / 2) ht (Real.exp s) hx1
  have h2 := hall (T / 2) ht (Real.exp (2 * s)) hx2
  have hmono : P.real {ω | Real.exp (2 * s) < f (X (T / 2) ω)} ≤
      P.real {ω | Real.exp s < f (X (T / 2) ω)} := by
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    exact lt_trans (Real.exp_lt_exp.mpr (by linarith)) hω
  rw [h1, h2, Real.log_exp, Real.log_exp, ← Real.exp_mul, ← Real.exp_mul] at hmono
  have e2 : 2 * s * -α = s * -α + s * -α := by ring
  rw [e2, Real.exp_add] at hmono
  have hE : s * -α + 1 ≤ Real.exp (s * -α) := Real.add_one_le_exp _
  have hEpos : 0 < Real.exp (s * -α) := Real.exp_pos _
  nlinarith [mul_pos (mul_pos hEpos hs0) (show 0 < 2 * Real.exp (s * -α) - 1 by linarith)]

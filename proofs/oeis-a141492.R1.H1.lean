import OMAReductions.R_oeis_a141492_R1
import Mathlib

namespace A141492W

lemma u_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x - 2) * Real.exp x + x + 2 := by
  let u : ℝ → ℝ := fun x => (x - 2) * Real.exp x + x + 2
  have hd : ∀ y, HasDerivAt u ((1 * Real.exp y + (y - 2) * Real.exp y) + 1) y := by
    intro y
    have := (((hasDerivAt_id y).sub_const 2).mul (Real.hasDerivAt_exp y)).add (hasDerivAt_id y)
    exact this.add_const 2
  have hmono : Monotone u := by
    apply monotone_of_deriv_nonneg
    · intro y; exact (hd y).differentiableAt
    · intro y
      rw [(hd y).deriv]
      have h1 := Real.add_one_le_exp (-y)
      have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
      have h3 : 0 < Real.exp y := Real.exp_pos y
      nlinarith
  have := hmono hx
  simpa [u] using this

lemma g_pos (x : ℝ) (hx : 0 < x) :
    0 < (x ^ 2 - 6 * x + 12) * Real.exp x - (x ^ 2 + 6 * x + 12) := by
  have hT := Real.sum_le_exp_of_nonneg hx.le 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  norm_num at hT
  have hq : 0 < x ^ 2 - 6 * x + 12 := by nlinarith [sq_nonneg (x - 3)]
  have hk := mul_le_mul_of_nonneg_left hT hq.le
  have hp : 0 < x ^ 5 * (x ^ 2 - x + 2) := by
    have : 0 < x ^ 2 - x + 2 := by nlinarith [sq_nonneg (x - 1)]
    positivity
  nlinarith

end A141492W

theorem OMA.solution : OMA.R_oeis_a141492_R1.H1 := by
  intro x hx
  have hE : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have hE1 : 0 < Real.exp x - 1 := by linarith
  have hu := A141492W.u_nonneg x hx.le
  have hg := A141492W.g_pos x hx
  constructor
  · have e : 1 / (Real.exp x - 1) - 1 / x + 1 / 2 =
        ((x - 2) * Real.exp x + x + 2) / (2 * x * (Real.exp x - 1)) := by
      field_simp; ring
    rw [e]; positivity
  · have e : x / 12 - (1 / (Real.exp x - 1) - 1 / x + 1 / 2) =
        ((x ^ 2 - 6 * x + 12) * Real.exp x - (x ^ 2 + 6 * x + 12)) / (12 * x * (Real.exp x - 1)) := by
      field_simp; ring
    have : 0 < x / 12 - (1 / (Real.exp x - 1) - 1 / x + 1 / 2) := by rw [e]; positivity
    linarith

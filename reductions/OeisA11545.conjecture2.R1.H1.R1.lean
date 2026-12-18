import OMAReductions.R_OeisA11545_conjecture2_R1

-- Reduction OeisA11545.conjecture2.R1.H1.R1 of step OeisA11545.conjecture2.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA11545_conjecture2_R1_H1_R1

/-- The block of digits from position `n + 1` through `2 * n` contains a digit below nine. -/
def H1 : Prop :=
  ∀ n : ℕ, 511 ≤ n →
    let m : ℤ := 10 ^ n
    ⌊Real.pi * (m : ℝ) ^ 2⌋ % m ≠ m - 1

/-- Bound the next seven digits when positions `n + 1` through `2 * n`
are `n - 1` nines followed by an eight. -/
def H2 : Prop :=
  ∀ n : ℕ, 511 ≤ n →
    let m : ℤ := 10 ^ n
    let y : ℝ := Real.pi * (m : ℝ) ^ 2
    ⌊y⌋ % m = m - 2 → ⌊10000000 * Int.fract y⌋ < 9528025

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture2_R1.H1 := by
  intro noNines nextDigits
  unfold OMA.R_OeisA11545_conjecture2_R1.H1
  intro n hn
  let m : ℤ := 10 ^ n
  let x : ℝ := Real.pi * (m : ℝ)
  let y : ℝ := Real.pi * (m : ℝ) ^ 2
  let r : ℤ := ⌊y⌋ % m
  change (1.0471975 : ℝ) < (m : ℝ) * ((⌊x⌋ + 1 : ℤ) : ℝ) - y
  have hm : 0 < m := by positivity
  have hy : y = x * (m : ℝ) := by
    dsimp [x, y]
    ring
  have hdiv : ⌊y⌋ / m = ⌊x⌋ := by
    rw [hy, Int.mul_cast_floor_div_cancel_of_pos hm]
  have hfloor : r + m * ⌊x⌋ = ⌊y⌋ := by
    rw [← hdiv]
    exact Int.emod_add_mul_ediv ⌊y⌋ m
  have hfloorReal :
      (r : ℝ) + (m : ℝ) * (⌊x⌋ : ℝ) = (⌊y⌋ : ℝ) := by
    exact_mod_cast hfloor
  have hgap : (m : ℝ) * ((⌊x⌋ + 1 : ℤ) : ℝ) - y =
      (m : ℝ) - (r : ℝ) - Int.fract y := by
    push_cast
    linarith only [hfloorReal, Int.fract_add_floor y]
  rw [hgap]
  have hr : r < m := Int.emod_lt_of_pos _ hm
  have hne : r ≠ m - 1 := noNines n hn
  by_cases hedge : r = m - 2
  · have hdigits : ⌊10000000 * Int.fract y⌋ < 9528025 := nextDigits n hn hedge
    have hf : 10000000 * Int.fract y < (9528025 : ℝ) := by
      exact Int.floor_lt.mp hdigits
    have hcast : (r : ℝ) = (m : ℝ) - 2 := by exact_mod_cast hedge
    linarith only [hf, hcast]
  · have hr' : r ≤ m - 3 := by omega
    have hcast : (r : ℝ) ≤ (m : ℝ) - 3 := by exact_mod_cast hr'
    linarith only [hcast, Int.fract_lt_one y]

end OMA.R_OeisA11545_conjecture2_R1_H1_R1

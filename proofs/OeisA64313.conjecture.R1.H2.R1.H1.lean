import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1
import Mathlib

-- Step OeisA64313.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA64313.conjecture.R1.H2.R1

/-!
# OeisA64313.conjecture.R1.H2.R1.H1

Bridge: with `x = n ^ 2 / (4 π) - π / 12 ≥ 0` and `k = ⌊x⌋₊` we have `12 π k + π ^ 2 ≤ 3 n ^ 2`, and
`12000 π (x - k) n ^ 2 = 1000 n ^ 2 (3 n ^ 2 - π ^ 2 - 12 π k) ≥ 2172 π`, so
`Int.fract x = x - k ≥ 0.181 / n ^ 2`.
-/

theorem OMA.solution : OMA.R_OeisA64313_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12 with hx
  have e : 12 * Real.pi * x = 3 * (n : ℝ) ^ 2 - Real.pi ^ 2 := by
    rw [hx]
    field_simp
    ring
  have hx0 : 0 ≤ x := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hfl : Int.fract x = x - ((⌊x⌋₊ : ℕ) : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor hx0]
    push_cast
    ring
  have hk : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
  generalize ⌊x⌋₊ = k at hfl hk
  have hkey : 12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
  have h2 := h n k hn hkey
  rw [hfl]
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hnpos]
  have h3 : 12000 * Real.pi * ((x - (k : ℝ)) * (n : ℝ) ^ 2) =
      1000 * (n : ℝ) ^ 2 * (12 * Real.pi * x - 12 * Real.pi * k) := by ring
  rw [e] at h3
  have h4 : 2172 * Real.pi ≤ 12000 * Real.pi * ((x - (k : ℝ)) * (n : ℝ) ^ 2) := by
    rw [h3]
    nlinarith [h2]
  have h5 : 181 / 1000 * (12000 * Real.pi) ≤ ((x - (k : ℝ)) * (n : ℝ) ^ 2) * (12000 * Real.pi) := by
    nlinarith [h4]
  exact le_of_mul_le_mul_right h5 (by positivity)

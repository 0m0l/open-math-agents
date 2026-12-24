import OMAStatements.S_mo_394085
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem OMA.solution : type_of% @OMA.S_mo_394085.main := by
  intro d c₁ c₂ s lam hd hc₁ hc₂ hlo hhi
  have hp : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(2 * (1 + s) / d))) ↔ d / 2 - 1 < s := by
    have hshift := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(2 * (1 + s) / d))) 1
    rw [hshift, Real.summable_nat_rpow]
    constructor
    · intro h
      have h1 : 1 < 2 * (1 + s) / d := by linarith
      have h2 : d < 2 * (1 + s) := (one_lt_div hd).mp h1
      linarith
    · intro h
      have h2 : d < 2 * (1 + s) := by linarith
      have h1 : 1 < 2 * (1 + s) / d := (one_lt_div hd).mpr h2
      linarith
  rw [← hp]
  have hterm : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (2 / d)) ^ (-(1 + s)) =
      ((k + 1 : ℕ) : ℝ) ^ (-(2 * (1 + s) / d)) := by
    intro k
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
    congr 1
    ring
  have hpos_k : ∀ k : ℕ, 0 < ((k + 1 : ℕ) : ℝ) ^ (2 / d) := fun k => by positivity
  have hpos_lam : ∀ k : ℕ, 0 < lam (k + 1) := fun k =>
    lt_of_lt_of_le (mul_pos hc₁ (hpos_k k)) (hlo k)
  by_cases hs : 0 ≤ 1 + s
  · have hneg : -(1 + s) ≤ 0 := by linarith
    constructor
    · intro hsum
      have hle : ∀ k : ℕ,
          c₂ ^ (-(1 + s)) * ((k + 1 : ℕ) : ℝ) ^ (-(2 * (1 + s) / d)) ≤
            (lam (k + 1)) ^ (-(1 + s)) := by
        intro k
        rw [← hterm k, ← Real.mul_rpow hc₂.le (hpos_k k).le]
        exact Real.rpow_le_rpow_of_nonpos (hpos_lam k) (hhi k) hneg
      have hsum_scaled : Summable (fun k : ℕ =>
          c₂ ^ (-(1 + s)) * ((k + 1 : ℕ) : ℝ) ^ (-(2 * (1 + s) / d))) :=
        Summable.of_nonneg_of_le (fun k => by positivity) hle hsum
      have hc2_pos : 0 < c₂ ^ (-(1 + s)) := Real.rpow_pos_of_pos hc₂ _
      have hmul := hsum_scaled.mul_left (c₂ ^ (-(1 + s)))⁻¹
      simpa only [inv_mul_cancel_left₀ hc2_pos.ne'] using hmul
    · intro hsum
      have hle : ∀ k : ℕ,
          (lam (k + 1)) ^ (-(1 + s)) ≤
            c₁ ^ (-(1 + s)) * ((k + 1 : ℕ) : ℝ) ^ (-(2 * (1 + s) / d)) := by
        intro k
        rw [← hterm k, ← Real.mul_rpow hc₁.le (hpos_k k).le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ (hpos_k k)) (hlo k) hneg
      exact Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (hpos_lam k).le _) hle (hsum.mul_left _)
  · have hpos_exp : 0 ≤ -(1 + s) := by linarith
    constructor
    · intro hsum
      have hle : ∀ k : ℕ,
          c₁ ^ (-(1 + s)) * ((k + 1 : ℕ) : ℝ) ^ (-(2 * (1 + s) / d)) ≤
            (lam (k + 1)) ^ (-(1 + s)) := by
        intro k
        rw [← hterm k, ← Real.mul_rpow hc₁.le (hpos_k k).le]
        exact Real.rpow_le_rpow (mul_pos hc₁ (hpos_k k)).le (hlo k) hpos_exp
      have hsum_scaled : Summable (fun k : ℕ =>
          c₁ ^ (-(1 + s)) * ((k + 1 : ℕ) : ℝ) ^ (-(2 * (1 + s) / d))) :=
        Summable.of_nonneg_of_le (fun k => by positivity) hle hsum
      have hc1_pos : 0 < c₁ ^ (-(1 + s)) := Real.rpow_pos_of_pos hc₁ _
      have hmul := hsum_scaled.mul_left (c₁ ^ (-(1 + s)))⁻¹
      simpa only [inv_mul_cancel_left₀ hc1_pos.ne'] using hmul
    · intro hsum
      have hle : ∀ k : ℕ,
          (lam (k + 1)) ^ (-(1 + s)) ≤
            c₂ ^ (-(1 + s)) * ((k + 1 : ℕ) : ℝ) ^ (-(2 * (1 + s) / d)) := by
        intro k
        rw [← hterm k, ← Real.mul_rpow hc₂.le (hpos_k k).le]
        exact Real.rpow_le_rpow (hpos_lam k).le (hhi k) hpos_exp
      exact Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (hpos_lam k).le _) hle (hsum.mul_left _)

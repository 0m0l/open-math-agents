import OMAReductions.R_Green36_green_36_R2
import Mathlib

/-!
Step H1 of reduction Green36.green_36.R2 (the bridge). Given `ε > 0`, pick `j` with `1 < ε * j`.
The integer bounds `n ^ (2j) ≤ X ^ j * n` and `X ^ j ≤ n ^ (2j+1)` give
`n ^ (2 - 1/j) ≤ X ≤ n ^ (2 + 1/j)` by taking `j`-th roots, and `n ≥ 1` turns these into the
`ε` bounds.
-/

namespace OMA.Green36R2H1

lemma low {N x a : ℝ} {j : ℕ} (hN : 0 ≤ N) (hx : 0 ≤ x) (hj : 0 < j)
    (h : N ^ a ≤ x ^ j) : N ^ (a / j) ≤ x := by
  by_contra hc
  push_neg at hc
  have hlt := pow_lt_pow_left₀ hc hx hj.ne'
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [← Real.rpow_natCast (N ^ (a / j)), ← Real.rpow_mul hN, div_mul_cancel₀ _ hj'] at hlt
  linarith

lemma up {N x a : ℝ} {j : ℕ} (hN : 0 ≤ N) (hx : 0 ≤ x) (hj : 0 < j)
    (h : x ^ j ≤ N ^ a) : x ≤ N ^ (a / j) := by
  by_contra hc
  push_neg at hc
  have hlt := pow_lt_pow_left₀ hc (Real.rpow_nonneg hN _) hj.ne'
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [← Real.rpow_natCast (N ^ (a / j)), ← Real.rpow_mul hN, div_mul_cancel₀ _ hj'] at hlt
  linarith

/-- The lower bridge for one quantity. -/
lemma lower_bridge {n j X : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hj : 0 < j) (hεj : 1 < ε * j)
    (h : n ^ (2 * j) ≤ X ^ j * n) : (n : ℝ) ^ (2 - ε) ≤ X := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < n := by linarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hr : (n : ℝ) ^ (2 * j) ≤ (X : ℝ) ^ j * n := by exact_mod_cast h
  have e : (n : ℝ) ^ ((2 : ℝ) * j - 1) = (n : ℝ) ^ (2 * j) / n := by
    rw [Real.rpow_sub hNpos, Real.rpow_one,
      show (2 : ℝ) * j = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h2 : (n : ℝ) ^ ((2 : ℝ) * j - 1) ≤ (X : ℝ) ^ j := by
    rw [e, div_le_iff₀ hNpos]
    exact hr
  have h3 := low hNpos.le (Nat.cast_nonneg X) hj h2
  have hexp : 2 - ε ≤ ((2 : ℝ) * j - 1) / j := by
    rw [le_div_iff₀ hjpos]
    nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp).trans h3

/-- The upper bridge. -/
lemma upper_bridge {n j X : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hj : 0 < j) (hεj : 1 < ε * j)
    (h : X ^ j ≤ n ^ (2 * j + 1)) : (X : ℝ) ≤ (n : ℝ) ^ (2 + ε) := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < n := by linarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have h2 : (X : ℝ) ^ j ≤ (n : ℝ) ^ (((2 * j + 1 : ℕ)) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast h
  have h3 := up hNpos.le (Nat.cast_nonneg X) hj h2
  have hexp : (((2 * j + 1 : ℕ)) : ℝ) / j ≤ 2 + ε := by
    rw [div_le_iff₀ hjpos]
    push_cast
    nlinarith
  exact h3.trans (Real.rpow_le_rpow_of_exponent_le hN1 hexp)

end OMA.Green36R2H1

open Filter in
theorem OMA.solution : OMA.R_Green36_green_36_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hjpos : 0 < j := by
    have : (0 : ℝ) < j := lt_trans (by positivity) hj
    exact_mod_cast this
  have hεj : 1 < ε * j := by
    rw [div_lt_iff₀ hε] at hj
    linarith
  refine ((h j hjpos).and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨⟨H, i1, i2, A, B, h1, h2, h3, hP⟩, hn⟩
  refine ⟨H, i1, i2, A, B, ?_, ?_, ?_, hP⟩
  · exact OMA.Green36R2H1.lower_bridge hn hjpos hεj h1
  · exact OMA.Green36R2H1.upper_bridge hn hjpos hεj h2
  · intro i
    have := OMA.Green36R2H1.lower_bridge hn hjpos hεj (h3 i)
    push_cast at this
    exact this

import OMAReductions.R_OeisA38098_conjecture2_R1

/-!
Reduction `OeisA38098.conjecture2.R1.H2.R1` of step `OeisA38098.conjecture2.R1.H2`.

Target: `pi((n + 1)^2) / (n + 1)^2 < pi(n^2) / n^2` for all `n > 15646`.
Cross-multiplying by `n^2 * (n + 1)^2 > 0` gives the exact algebraic equivalence:
`pi((n + 1)^2) / (n + 1)^2 < pi(n^2) / n^2 ↔ n^2 * (pi((n + 1)^2) - pi(n^2)) < (2 * n + 1) * pi(n^2)`.

We decouple the right-hand lower bound and left-hand interval prime-count upper bound
via the 4-term truncated logarithmic integral density
`S(n) = 1/L + 1/L^2 + 2/L^3 + 6/L^4`, where `L = log(n^2)`:
- `H1`: `pi(n^2) ≥ n^2 * S(n)` for all `n > 15646`.
- `H2`: `pi((n + 1)^2) - pi(n^2) < (2 * n + 1) * S(n)` for all `n > 15646`.
`main` proves the exact cross-multiplication equivalence and combines `H1` and `H2`.
-/

namespace OMA.R_OeisA38098_conjecture2_R1_H2_R1

private theorem ratio_lt_iff_gap_lt (n : ℕ) (hn : 0 < n) :
    (Nat.primeCounting ((n + 1) ^ 2) : ℚ) / ((n + 1) ^ 2 : ℚ) <
      (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) ↔
    (n : ℝ) ^ 2 * ((Nat.primeCounting ((n + 1) ^ 2) : ℝ) - (Nat.primeCounting (n ^ 2) : ℝ)) <
      (2 * (n : ℝ) + 1) * (Nat.primeCounting (n ^ 2) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  have hden1 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hid : ((n : ℝ) + 1) ^ 2 = (n : ℝ) ^ 2 + (2 * (n : ℝ) + 1) := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

private theorem ratio_lt_of_bounds (n : ℕ) (hn : 0 < n) (S : ℝ)
    (h1 : (n : ℝ) ^ 2 * S ≤ (Nat.primeCounting (n ^ 2) : ℝ))
    (h2 : (Nat.primeCounting ((n + 1) ^ 2) : ℝ) - (Nat.primeCounting (n ^ 2) : ℝ) <
      (2 * (n : ℝ) + 1) * S) :
    (Nat.primeCounting ((n + 1) ^ 2) : ℚ) / ((n + 1) ^ 2 : ℚ) <
      (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) := by
  rw [ratio_lt_iff_gap_lt n hn]
  have hnsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h2n1 : (0 : ℝ) ≤ 2 * (n : ℝ) + 1 := by positivity
  have hmul2 :
      (n : ℝ) ^ 2 * ((Nat.primeCounting ((n + 1) ^ 2) : ℝ) - (Nat.primeCounting (n ^ 2) : ℝ)) <
        (n : ℝ) ^ 2 * ((2 * (n : ℝ) + 1) * S) :=
    mul_lt_mul_of_pos_left h2 hnsq
  have hmul1 :
      (2 * (n : ℝ) + 1) * ((n : ℝ) ^ 2 * S) ≤
        (2 * (n : ℝ) + 1) * (Nat.primeCounting (n ^ 2) : ℝ) :=
    mul_le_mul_of_nonneg_left h1 h2n1
  linarith

/-- Lower bound on `pi(n^2)` using the 4-term asymptotic expansion of `li(n^2)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 15646 < n →
    (n : ℝ) ^ 2 *
      (1 / Real.log ((n : ℝ) ^ 2) + 1 / Real.log ((n : ℝ) ^ 2) ^ 2 +
        2 / Real.log ((n : ℝ) ^ 2) ^ 3 + 6 / Real.log ((n : ℝ) ^ 2) ^ 4) ≤
      (Nat.primeCounting (n ^ 2) : ℝ)

/-- Upper bound on the prime count in `(n^2, (n + 1)^2]` matching the `H1` density. -/
def H2 : Prop :=
  ∀ n : ℕ, 15646 < n →
    (Nat.primeCounting ((n + 1) ^ 2) : ℝ) - (Nat.primeCounting (n ^ 2) : ℝ) <
      (2 * (n : ℝ) + 1) *
        (1 / Real.log ((n : ℝ) ^ 2) + 1 / Real.log ((n : ℝ) ^ 2) ^ 2 +
          2 / Real.log ((n : ℝ) ^ 2) ^ 3 + 6 / Real.log ((n : ℝ) ^ 2) ^ 4)

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture2_R1.H2 := by
  intro h1 h2 n hn
  exact ratio_lt_of_bounds n (by omega) _ (h1 n hn) (h2 n hn)

end OMA.R_OeisA38098_conjecture2_R1_H2_R1

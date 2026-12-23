import OMAReductions.R_oeis_a381464_R2_H1_R1

/-!
Splits the forced-index residual `OMA.R_oeis_a381464_R2_H1_R1.H3` by whether `q` is a
perfect square:
- `H1`: neither `t*(t+1) = q*r^2` nor `t*(t+2) = q*r^2` holds when `q` is a square
  (provable without `sorry` by squeezing consecutive squares).
- `H2`: `t*(t+1) ≠ q*(m*q)^2` when `q` is non-square.
- `H3`: `(t+1)^2 ≠ q*(m*q)^2 + 1` when `q` is non-square.
-/

namespace OMA.R_oeis_a381464_R2_H1_R1_H3_R1

open OMA.S_oeis_a381464

/-- Neither equation has a solution with `2 ≤ q`, `1 ≤ r`, and `q` a perfect square. -/
def H1 : Prop :=
  ∀ q r t : ℕ, 2 ≤ q → 1 ≤ r → (∃ k : ℕ, q = k ^ 2) →
    (t * (t + 1) = q * r ^ 2 ∨ t * (t + 2) = q * r ^ 2) → False

/-- Non-square `q` case of the `t*(t+1)` shape with forced `r = m*q`. -/
def H2 : Prop :=
  ∀ m q t : ℕ, 2 ≤ q → 2 ≤ m → a m = q → (¬ ∃ k : ℕ, q = k ^ 2) →
    t * (t + 1) ≠ q * (m * q) ^ 2

/-- Non-square `q` case of the `t*(t+2)` shape, rewritten as `(t+1)^2 = q*(m*q)^2 + 1`. -/
def H3 : Prop :=
  ∀ m q t : ℕ, 2 ≤ q → 2 ≤ m → a m = q → (¬ ∃ k : ℕ, q = k ^ 2) →
    (t + 1) ^ 2 ≠ q * (m * q) ^ 2 + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a381464_R2_H1_R1.H3 := by
  intro h₁ h₂ h₃ m q r t hq hm ham hr heq
  subst hr
  by_cases hsq : ∃ k : ℕ, q = k ^ 2
  · exact h₁ q (m * q) t hq (by nlinarith) hsq heq
  · rcases heq with hA | hB
    · exact h₂ m q t hq hm ham hsq hA
    · have hB' : (t + 1) ^ 2 = q * (m * q) ^ 2 + 1 := by
        calc (t + 1) ^ 2 = t * (t + 2) + 1 := by ring
        _ = q * (m * q) ^ 2 + 1 := by rw [hB]
      exact h₃ m q t hq hm ham hsq hB'

end OMA.R_oeis_a381464_R2_H1_R1_H3_R1

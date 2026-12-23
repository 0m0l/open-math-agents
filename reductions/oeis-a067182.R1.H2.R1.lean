import OMAReductions.R_oeis_a067182_R1

-- Reduction oeis-a067182.R1.H2.R1 of step oeis-a067182.R1.H2
-- Credit: @vincentmele

namespace OMA.R_oeis_a067182_R1_H2_R1

open OMA.S_oeis_a067182

/-- Boundary case `q = 0`: a finite check over `256 ≤ r < 300`. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 300 → 256 ≤ r → 50 ≤ Nat.fib r % 100 →
    digitSum (Nat.fib r / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤ r + 92

/-- Asymptotic case `q ≥ 1`. -/
def H2 : Prop :=
  ∀ q r : ℕ, 1 ≤ q → r < 300 → 256 ≤ r + 300 * q → 50 ≤ Nat.fib r % 100 →
    digitSum (Nat.fib (r + 300 * q) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤
      r + 300 * q + 92

theorem main : H1 → H2 → OMA.R_oeis_a067182_R1.H2 := by
  intro h1 h2 q r hr hge hlt
  by_cases hq : q = 0
  · subst q
    exact h1 r hr (by simpa using hge) hlt
  · exact h2 q r (by omega) hr hge hlt

end OMA.R_oeis_a067182_R1_H2_R1

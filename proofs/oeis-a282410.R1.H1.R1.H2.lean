import OMAReductions.R_oeis_a282410_R1_H1_R1
import Mathlib

namespace Q27A282410

/-- The central-type binomial coefficient through factorials, as a Boolean test. -/
def chk (p : ℕ) : Bool :=
  (2 * p - 1).factorial / ((p - 1).factorial * p.factorial) % p ^ 5 != 1

theorem chk_all : ∀ p < 1001, 5 ≤ p → chk p = true := by decide +kernel

theorem sol : OMA.R_oeis_a282410_R1_H1_R1.H2 := by
  intro p _ h5 h1000
  have h := chk_all p (by omega) h5
  have hc : Nat.choose (2 * p - 1) (p - 1) =
      (2 * p - 1).factorial / ((p - 1).factorial * p.factorial) := by
    rw [Nat.choose_eq_factorial_div_factorial (by omega)]
    congr 3; omega
  rw [hc]
  simpa [chk] using h

end Q27A282410

theorem OMA.solution : OMA.R_oeis_a282410_R1_H1_R1.H2 := Q27A282410.sol

import OMAReductions.R_oeis_a202274_R1
import Mathlib

-- Reduction oeis-a202274.R1.H2.R1: for an odd prime p and even e ≥ 4, sigma(p^e) is not of the
-- form 2^m - 1. Work modulo 4: 2^m - 1 ≡ 3 for m ≥ 2 (and 2^m - 1 ≤ 1 for m ≤ 1), while
--   p ≡ 3 (mod 4): the terms 1, p, p^2, ... alternate 1, 3, 1, 3, ..., so sigma(p^e) ≡ 1;
--   p ≡ 1 (mod 4), e ≡ 0 (mod 4): every term is 1, so sigma(p^e) ≡ e + 1 ≡ 1.
-- These cases are settled by this congruence (H1, elementary). The remaining case is
-- p ≡ 1 (mod 4) with e ≡ 2 (mod 4), where sigma(p^e) ≡ 3 (mod 4) (H2).

namespace OMA.R_oeis_a202274_R1_H2_R1

/-- The cases decided modulo `4`: `p ≡ 3 (mod 4)`, or `e ≡ 0 (mod 4)`. -/
def H1 : Prop := ∀ p e m : ℕ, p.Prime → Odd p → Even e → 4 ≤ e → (p % 4 = 3 ∨ e % 4 = 0) →
  ArithmeticFunction.sigma 1 (p ^ e) ≠ 2 ^ m - 1

/-- The remaining case: `p ≡ 1 (mod 4)` and `e ≡ 2 (mod 4)`. -/
def H2 : Prop := ∀ p e m : ℕ, p.Prime → p % 4 = 1 → e % 4 = 2 → 4 ≤ e →
  ArithmeticFunction.sigma 1 (p ^ e) ≠ 2 ^ m - 1

theorem main : H1 → H2 → OMA.R_oeis_a202274_R1.H2 := by
  intro h1 h2 p e m hp hodd he he4
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hodd with ⟨t, rfl⟩; omega
  have he4' : e % 4 = 0 ∨ e % 4 = 2 := by
    rcases he with ⟨t, rfl⟩; omega
  rcases hp4 with hp1 | hp3
  · rcases he4' with he0 | he2
    · exact h1 p e m hp hodd he he4 (Or.inr he0)
    · exact h2 p e m hp hp1 he2 he4
  · exact h1 p e m hp hodd he he4 (Or.inl hp3)

end OMA.R_oeis_a202274_R1_H2_R1

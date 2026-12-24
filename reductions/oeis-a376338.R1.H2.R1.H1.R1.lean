import OMAReductions.R_oeis_a376338_R1_H2_R1

-- Reduction oeis-a376338.R1.H2.R1.H1.R1 of step oeis-a376338.R1.H2.R1.H1
-- Credit: @theopavlove

namespace OMA.R_oeis_a376338_R1_H2_R1_H1_R1

open Nat OMA.S_oeis_a376338

/-- Among squares of primes p ≡ 3 (mod 4), the only term is 49. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → IsTerm (p ^ 2) → p ^ 2 = 49

/-- No higher odd-prime-power p^e with e ≥ 3 and p ≡ 3 (mod 4) is a term. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p % 4 = 3 → 3 ≤ e → ¬ IsTerm (p ^ e)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R1.H1 := by
  intro h1 h2 p e hp hmod he ht
  have he2 : e = 2 ∨ 3 ≤ e := by omega
  rcases he2 with rfl | he3
  · exact h1 p hp hmod ht
  · exact (h2 p e hp hmod he3 ht).elim

end OMA.R_oeis_a376338_R1_H2_R1_H1_R1

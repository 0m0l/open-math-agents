import OMAReductions.R_oeis_a239963_R1

namespace OMA.R_oeis_a239963_R1_H2_R1

open OMA.S_oeis_a239963

/-- The extension from 3000 through 50000. -/
def H1 : Prop :=
  ∀ p : ℕ, 3000 < p → p ≤ 50000 → p.Prime →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p

/-- The remaining primes beyond the verified interval. -/
def H2 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p

theorem main : H1 → H2 → OMA.R_oeis_a239963_R1.H2 := by
  intro h1 h2 p hlo hp _
  exact (le_or_gt p 50000).elim (fun h => h1 p hlo h hp) (fun h => h2 p h hp)

end OMA.R_oeis_a239963_R1_H2_R1

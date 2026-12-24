import OMAReductions.R_mo_503833_R2

namespace OMA.R_mo_503833_R2_H2_R1

open Polynomial
open OMA.S_mo_503833 (g)

/-- Concrete prime case `p = 5`. -/
def H1 : Prop :=
  0 < (g 5).natDegree ∧
    ∀ q : ℚ[X], q.Monic → 0 < q.natDegree →
      q.natDegree ≤ (g 5).natDegree / 2 → ¬ q ∣ g 5

/-- Remaining primes `7 ≤ p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    0 < (g p).natDegree ∧
      ∀ q : ℚ[X], q.Monic → 0 < q.natDegree →
        q.natDegree ≤ (g p).natDegree / 2 → ¬ q ∣ g p

theorem main : H1 → H2 → OMA.R_mo_503833_R2.H2 := by
  intro h1 h2 p hp hp5
  by_cases h5 : p = 5
  · subst h5
    exact h1
  · have hp7 : 7 ≤ p := by
      by_contra hlt
      have h6 : p = 6 := by omega
      subst h6
      norm_num at hp
    exact h2 p hp hp7

end OMA.R_mo_503833_R2_H2_R1

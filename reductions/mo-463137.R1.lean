import OMAStatements.S_mo_463137

/-!
# Reduction of `mo-463137`

Splits the strong claim (fixed modulus and remainder) from the weak claim (infinitely many primes across varying parameters).
-/

namespace OMA.R_mo_463137_R1

open OMA.S_mo_463137

/-- Strong claim: infinitely many positive `t` give primes for some fixed `m ≥ 2` and `r < m`. -/
def H1 : Prop :=
  ∃ m r : ℕ, 2 ≤ m ∧ r < m ∧
    {t : ℕ | 0 < t ∧ Nat.Prime (value m r t)}.Infinite

/-- Weak claim: infinitely many primes arise as `value m r t`. -/
def H2 : Prop :=
  {p : ℕ | Nat.Prime p ∧
    ∃ m r t : ℕ, 2 ≤ m ∧ r < m ∧ p = value m r t}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_463137.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_463137_R1

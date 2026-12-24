import OMAStatements.S_oeis_a387043

/-!
Split the even and odd prime-plus-three-consecutive-primes conjectures in OEIS A387043 into H1 and H2.
-/

namespace OMA.R_oeis_a387043_R1

def H1 : Prop :=
  ∀ n : ℕ, 12 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
    2 * n = p + OMA.S_oeis_a387043.prime k + OMA.S_oeis_a387043.prime (k + 1) + OMA.S_oeis_a387043.prime (k + 2)

def H2 : Prop :=
  ∀ n : ℕ, 135 < n → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
    2 * n + 1 = 2 * p + OMA.S_oeis_a387043.prime k + OMA.S_oeis_a387043.prime (k + 1) + OMA.S_oeis_a387043.prime (k + 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387043.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a387043_R1

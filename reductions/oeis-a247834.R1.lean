import OMAStatements.S_oeis_a247834

/-!
Split OEIS A247834 into three independent parts:
H1: for prime p, occurs (p^3) implies p ≠ 3;
H2: for prime p ≠ 3, p^3 occurs;
H3: every occurring m is a product of three primes p ≤ q ≤ r.
-/

namespace OMA.R_oeis_a247834_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → OMA.S_oeis_a247834.occurs (p ^ 3) → p ≠ 3

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 3 → OMA.S_oeis_a247834.occurs (p ^ 3)

def H3 : Prop :=
  ∀ m : ℕ, OMA.S_oeis_a247834.occurs m → ∃ p q r : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ m = p * q * r

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a247834.main := by
  intro h1 h2 h3
  refine ⟨fun p hp => ⟨h1 p hp, h2 p hp⟩, h3⟩

end OMA.R_oeis_a247834_R1

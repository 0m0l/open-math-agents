import OMAStatements.S_oeis_a257928

/-!
Split the two independent prime-counting product and sum conjectures in OEIS A257928 into H1 and H2.
-/

namespace OMA.R_oeis_a257928_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧
    Nat.primeCounting (p * n) = Nat.primeCounting (q * n) * Nat.primeCounting (r * n)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    Nat.primeCounting (p * n) = Nat.primeCounting (q * n) + Nat.primeCounting (r * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257928.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a257928_R1

import OMAReductions.R_mo_297601_R1

namespace OMA.R_mo_297601_R1_H2_R1

/-- Even case of `mo-297601.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 10 ≤ n → n % 4 = 2 →
    (∀ a b p : ℕ, 0 < b → b < a → a ≤ n → p.Prime → p ≤ n → n + b ^ p ≠ a ^ p) →
    ∃ a b p q : ℕ, Odd a ∧ Odd b ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ n + b ^ q = a ^ p

/-- Odd case of `mo-297601.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 10 ≤ n → n % 4 = 2 →
    (∀ a b p : ℕ, 0 < b → b < a → a ≤ n → p.Prime → p ≤ n → n + b ^ p ≠ a ^ p) →
    ∃ a b p q : ℕ, Odd a ∧ Odd b ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ n + b ^ q = a ^ p

theorem main : H1 → H2 → OMA.R_mo_297601_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mo_297601_R1_H2_R1

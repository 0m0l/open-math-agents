import OMAReductions.R_mo_135608_R1

namespace OMA.R_mo_135608_R1_H2_R1

/-- Even case of `mo-135608.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 200 < n → (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p)

/-- Odd case of `mo-135608.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 200 < n → (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p)

theorem main : H1 → H2 → OMA.R_mo_135608_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mo_135608_R1_H2_R1

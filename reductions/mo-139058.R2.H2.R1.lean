import OMAReductions.R_mo_139058_R2

namespace OMA.R_mo_139058_R2_H2_R1

/-- Even case of `mo-139058.R2.H2`. -/
def H1 : Prop :=
  ∀ d : ℕ, Even d → 0 < d → 6 ∣ d → ∀ a : ℕ → ℕ, a 0 < d →
    (∀ n, a (n + 1) < 2 ^ n * d ∧ a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d]) →
    (∀ n, ∃ k, a n < a (n + 2 * k)) →
    ¬ (∀ n, (a n).Prime ∧ (a n + 2 ^ n * d).Prime ∧ ¬ (a (n + 1) + 2 ^ n * d).Prime)

/-- Odd case of `mo-139058.R2.H2`. -/
def H2 : Prop :=
  ∀ d : ℕ, Odd d → 0 < d → 6 ∣ d → ∀ a : ℕ → ℕ, a 0 < d →
    (∀ n, a (n + 1) < 2 ^ n * d ∧ a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d]) →
    (∀ n, ∃ k, a n < a (n + 2 * k)) →
    ¬ (∀ n, (a n).Prime ∧ (a n + 2 ^ n * d).Prime ∧ ¬ (a (n + 1) + 2 ^ n * d).Prime)

theorem main : H1 → H2 → OMA.R_mo_139058_R2.H2 := by
  intro h1 h2 d
  rcases Nat.even_or_odd d with he | ho
  · exact h1 d he
  · exact h2 d ho

end OMA.R_mo_139058_R2_H2_R1

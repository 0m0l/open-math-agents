import OMAStatements.S_mo_515117

-- Credit: @bigdegenenergy.

namespace OMA.R_mo_515117_R2

open scoped BigOperators

/-- The first full residue period after each strict threshold. -/
def H1 : Prop :=
  ∀ Q : ℕ → Prop,
    (∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧
      (m = p ∨ m = p + 2 ∨ m = p + 6 ∨ m = p + 8)) →
    ∀ A : ℕ → Prop,
    (∀ n, A n ↔
      (n % 30 = 22 ∧ n % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 24 ∧ (n - 2) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 28 ∧ (n - 6) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 0 ∧ (n - 8) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ))) →
    (∀ n, 1560 < n → n ≤ 1770 → A n →
      ∃ T : Finset ℕ, T.card ≤ 6 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n) ∧
    (∀ n, 53370 < n → n ≤ 53580 → A n →
      ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n)

/-- The complementary, unbounded ranges. -/
def H2 : Prop :=
  ∀ Q : ℕ → Prop,
    (∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧
      (m = p ∨ m = p + 2 ∨ m = p + 6 ∨ m = p + 8)) →
    ∀ A : ℕ → Prop,
    (∀ n, A n ↔
      (n % 30 = 22 ∧ n % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 24 ∧ (n - 2) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 28 ∧ (n - 6) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) ∨
      (n % 30 = 0 ∧ (n - 8) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ))) →
    (∀ n, 1770 < n → A n →
      ∃ T : Finset ℕ, T.card ≤ 6 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n) ∧
    (∀ n, 53580 < n → A n →
      ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_515117.main := by
  intro h1 h2 Q hQ A hA
  obtain ⟨small6, small4⟩ := h1 Q hQ A hA
  obtain ⟨large6, large4⟩ := h2 Q hQ A hA
  constructor
  · intro n hn ha
    by_cases h : n ≤ 1770
    · exact small6 n hn h ha
    · exact large6 n (Nat.lt_of_not_ge h) ha
  · intro n hn ha
    by_cases h : n ≤ 53580
    · exact small4 n hn h ha
    · exact large4 n (Nat.lt_of_not_ge h) ha

end OMA.R_mo_515117_R2

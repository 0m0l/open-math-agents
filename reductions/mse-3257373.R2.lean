import OMAStatements.S_mse_3257373

/- Reduction credit: @bigdegenenergy. -/

namespace OMA.R_mse_3257373_R2

/-- The trivial-zero range and the initial segment containing the known prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (Even n ∨ n ≤ 23) →
    ((∃ p : ℕ, p.Prime ∧ OMA.S_mse_3257373.floorZetaNeg n = (p : ℤ)) ↔ n = 23)

/-- The open remainder: no later odd index gives a positive prime floor. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 23 < n →
    ¬ ∃ p : ℕ, p.Prime ∧ OMA.S_mse_3257373.floorZetaNeg n = (p : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_mse_3257373.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 23
  · exact h1 n hn (Or.inr hle)
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn (Or.inl he)
    · have hgt : 23 < n := Nat.lt_of_not_ge hle
      exact ⟨fun hp => (h2 n ho hgt hp).elim,
        fun heq => (hle heq.le).elim⟩

end OMA.R_mse_3257373_R2

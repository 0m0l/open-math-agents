import OMAReductions.R_mo_352195_R1

namespace OMA.R_mo_352195_R1_H2_R1

/-- Even case of `mo-352195.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℤ) - 1 * N| < 2 * N

/-- Odd case of `mo-352195.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℤ) - 1 * N| < 2 * N

theorem main : H1 → H2 → OMA.R_mo_352195_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_352195_R1_H2_R1

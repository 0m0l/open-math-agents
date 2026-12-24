import OMAReductions.R_mo_513787_R1

namespace OMA.R_mo_513787_R1_H2_R1

/-- Even case of `mo-513787.R1.H2`. -/
def H1 : Prop :=
  ∀ l : ℕ, Even l → ∃ t : ℕ, 0 < t ∧ ∀ i < l, (1 + 4 * (i + 1) * t).Prime

/-- Odd case of `mo-513787.R1.H2`. -/
def H2 : Prop :=
  ∀ l : ℕ, Odd l → ∃ t : ℕ, 0 < t ∧ ∀ i < l, (1 + 4 * (i + 1) * t).Prime

theorem main : H1 → H2 → OMA.R_mo_513787_R1.H2 := by
  intro h1 h2 l
  rcases Nat.even_or_odd l with he | ho
  · exact h1 l he
  · exact h2 l ho

end OMA.R_mo_513787_R1_H2_R1

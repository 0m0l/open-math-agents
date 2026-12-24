import OMAReductions.R_mo_296166_R2

namespace OMA.R_mo_296166_R2_H2_R1

/-- Case `m % 4 = 1` of `mo-296166.R2.H2`. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 4 = 1 → OMA.S_mo_296166.StrongProbablePrime m → ¬ m.Prime →
    OMA.S_mo_296166.StrongProbablePrime (2 * m + 1) → (2 * m + 1).Prime

/-- Case `m % 4 = 3` of `mo-296166.R2.H2`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 4 = 3 → OMA.S_mo_296166.StrongProbablePrime m → ¬ m.Prime →
    OMA.S_mo_296166.StrongProbablePrime (2 * m + 1) → (2 * m + 1).Prime

/-- Even case of `mo-296166.R2.H2`. -/
def H3 : Prop :=
  ∀ m : ℕ, Even m → OMA.S_mo_296166.StrongProbablePrime m → ¬ m.Prime →
    OMA.S_mo_296166.StrongProbablePrime (2 * m + 1) → (2 * m + 1).Prime

theorem main : H1 → H2 → H3 → OMA.R_mo_296166_R2.H2 := by
  intro h1 h2 h3 m
  have hmod : m % 4 = 1 ∨ m % 4 = 3 ∨ Even m := by
    rcases Nat.even_or_odd m with he | ho
    · exact Or.inr (Or.inr he)
    · rcases Nat.odd_iff.mp ho with h2
      have h4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
      rcases h4 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rcases hmod with h | h | h
  · exact h1 m h
  · exact h2 m h
  · exact h3 m h

end OMA.R_mo_296166_R2_H2_R1

import OMAReductions.R_oeis_a000009_R1

namespace OMA.R_oeis_a000009_R1_H2_R1

/-- Even case of `oeis-a000009.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 0 < n → ∃ k : ℕ, ∃ terms : Fin k → ℕ,
      (∀ i, ∃ m : ℕ, 0 < m ∧ terms i = OMA.S_oeis_a000009.strictPartitionCount m) ∧
      (∑ i, terms i) = n ∧
      (∀ i j, i ≠ j → ¬ terms i ∣ terms j)

/-- Odd case of `oeis-a000009.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 0 < n → ∃ k : ℕ, ∃ terms : Fin k → ℕ,
      (∀ i, ∃ m : ℕ, 0 < m ∧ terms i = OMA.S_oeis_a000009.strictPartitionCount m) ∧
      (∑ i, terms i) = n ∧
      (∀ i j, i ≠ j → ¬ terms i ∣ terms j)

theorem main : H1 → H2 → OMA.R_oeis_a000009_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_oeis_a000009_R1_H2_R1

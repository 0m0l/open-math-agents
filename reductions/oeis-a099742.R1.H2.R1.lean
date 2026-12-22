import OMAReductions.R_oeis_a099742_R1

namespace OMA.R_oeis_a099742_R1_H2_R1

open OMA.S_oeis_a099742

/-- Modulo-30 lesser-twin wheel criterion: `M` is a lesser twin prime whenever `M ∈ {3, 5, 11, 17, 29}` or `M > 30` with `M % 30 ∈ {11, 17, 29}` and no prime `7 ≤ q ≤ √(M + 2)` divides `M` or `M + 2`. -/
def H1 : Prop :=
  ∀ M : ℕ,
    (M ∈ ({3, 5, 11, 17, 29} : Finset ℕ) ∨
      (30 < M ∧ M % 30 ∈ ({11, 17, 29} : Finset ℕ) ∧
        ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ M + 2 → ¬ q ∣ M ∧ ¬ q ∣ M + 2)) →
    IsLesserTwin M

/-- Existence of `B > 0` for `n > 1000` placing `((lesserTwin n - B^2)^2 + B).toNat` into the modulo-30 lesser-twin sieve. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ B : ℕ, 0 < B ∧
      let M := (((lesserTwin n : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat
      (M ∈ ({3, 5, 11, 17, 29} : Finset ℕ) ∨
        (30 < M ∧ M % 30 ∈ ({11, 17, 29} : Finset ℕ) ∧
          ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ M + 2 → ¬ q ∣ M ∧ ¬ q ∣ M + 2))

theorem main : H1 → H2 → OMA.R_oeis_a099742_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨B, hB, hM⟩ := h2 n hn
  exact ⟨B, hB, h1 _ hM⟩

end OMA.R_oeis_a099742_R1_H2_R1

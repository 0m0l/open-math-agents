import OMAReductions.R_oeis_a399907_R2

namespace OMA.R_oeis_a399907_R2_H2_R2

open OMA.S_oeis_a399907 Finset

/-- If all predicted omissions through row n occur, then these are the
only omissions there and the partial sums have exact triangular tails. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (∀ i : ℕ, 4 ≤ i → i ≤ n → ∀ k : ℕ, row i k + 1 ≠ row i 0) →
    (∀ v : ℕ, 0 < v → v ≠ row n 0 - 1 → ∃ k : ℕ, row n k = v) ∧
    ∃ K : ℕ, ∀ k ≥ K, (∑ i ∈ range k, row n i) + (row n 0 - 1) =
      ∑ i ∈ range (k+1), (i+1)

/-- The single exclusion needed in the remaining rows. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ k : ℕ, row n k + 1 ≠ row n 0

theorem main : H1 → H2 → OMA.R_oeis_a399907_R2.H2 := by
  intro force excluded n hn
  apply (force n (by omega) ?_).1
  intro i hi le k
  by_cases later : 13 ≤ i
  · exact excluded i later k
  · obtain ⟨holes,_,first,_⟩ := ParallelA399907.certified_rows i (by omega) (by omega)
    have h := ((holes _).mpr rfl).2 k
    have e := first hi
    omega

end OMA.R_oeis_a399907_R2_H2_R2

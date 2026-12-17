import OMAReductions.R_oeis_a034918_R1

/-!
# Reduction oeis-a034918.R1.H2.R1: base vs inductive Sylvester orders

The parent asks for a persymmetric Hadamard matrix of positive determinant
and order `2^k` for every `k`. That family splits into the seed orders
`k ≤ 1` (H1) and the inductive orders `k ≥ 2` obtained by Sylvester doubling
(H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a034918_R1_H2_R1

open OMA.S_oeis_a034918 Matrix

/-- Persymmetric Hadamard matrices of positive determinant exist in orders
    `1` and `2`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 1 → ∃ A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ,
    IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det

/-- Persymmetric Hadamard matrices of positive determinant exist in every
    order `2^k` with `k ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ,
    IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det

theorem main : H1 → H2 → OMA.R_oeis_a034918_R1.H2 := by
  intro hbase hind k
  by_cases hk : k ≤ 1
  · exact hbase k hk
  · have : 2 ≤ k := by omega
    exact hind k this

end OMA.R_oeis_a034918_R1_H2_R1

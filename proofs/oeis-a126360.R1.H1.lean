import OMAReductions.R_oeis_a126360_R1
import Mathlib

open OMA.S_oeis_a126360 Matrix PowerSeries

/-! The vector `ones` is killed by `P(A) = A ^ 3 - 4 A ^ 2 + 3 A + 1` (the adjacency matrix of the path on six vertices
with loops; `ones` lies in the span of its symmetric eigenvectors), checked by computation. Multiplying by `A ^ m`
gives the three-term recurrence for every `a (m + 4)`. -/

theorem a126360_key :
    adjacency ^ 3 *ᵥ ones + 3 • (adjacency ^ 1 *ᵥ ones) + ones = 4 • (adjacency ^ 2 *ᵥ ones) := by
  decide +kernel

theorem a126360_vec (m : ℕ) :
    adjacency ^ (m + 3) *ᵥ ones + 3 • (adjacency ^ (m + 1) *ᵥ ones) + adjacency ^ m *ᵥ ones =
      4 • (adjacency ^ (m + 2) *ᵥ ones) := by
  have h := congrArg (fun v => adjacency ^ m *ᵥ v) a126360_key
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add] at h
  exact h

theorem a126360_rec (m : ℕ) : a (m + 4) = 4 * a (m + 3) - 3 * a (m + 2) - a (m + 1) := by
  have h := congrArg (fun v : Fin 6 → ℤ => ∑ i, v i) (a126360_vec m)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib] at h
  simp only [← Finset.mul_sum, nsmul_eq_mul, Nat.cast_ofNat] at h
  show ∑ i, (adjacency ^ (m + 3) *ᵥ ones) i = 4 * ∑ i, (adjacency ^ (m + 2) *ᵥ ones) i -
    3 * ∑ i, (adjacency ^ (m + 1) *ᵥ ones) i - ∑ i, (adjacency ^ m *ᵥ ones) i
  linarith

theorem OMA.solution : OMA.R_oeis_a126360_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
  exact a126360_rec m

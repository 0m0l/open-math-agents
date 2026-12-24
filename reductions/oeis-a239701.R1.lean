import OMAStatements.S_oeis_a239701
import Mathlib

open OMA.S_oeis_a239701

namespace OMA.R_oeis_a239701_R1

/-- Caso acotado verificable computacionalmente: para todo `n` con `1 ≤ n ≤ 25`
existe un testigo `k` con `0 < k ≤ n` tal que `q n + k` es primo. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 25 →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime (strictPartitionNumber n + k)

/-- Caso general restante: la conjetura para todo `n > 25`. -/
def H2 : Prop :=
  ∀ n : ℕ, 25 < n →
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime (strictPartitionNumber n + k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239701.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 25
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a239701_R1

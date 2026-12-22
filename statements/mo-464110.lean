import Mathlib

/-! Source: https://mathoverflow.net/questions/464110 -/

namespace OMA.S_mo_464110

open Matrix
open scoped BigOperators

/-- The score of an index set, expressed entirely in terms of matrix entries. -/
def score {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, A i j * B j i

/-- The binary diagonal selected by an index set. -/
noncomputable def selector {n : ℕ} (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => if i ∈ s then 1 else 0

/-- An absolute-value expression for the maximum, starting from any eligible set. -/
noncomputable def value {n : ℕ} (m : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (initial : Finset (Fin n)) : ℝ :=
  ((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList.map (score A B)).foldl
    (fun x y => (x + y + |x - y|) / 2) (score A B initial)

theorem main : ∀ (n m : ℕ), m < n → ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosSemidef → B.PosSemidef → ∀ (initial : Finset (Fin n)), initial.card = m →
    IsGreatest {r : ℝ | ∃ s : Finset (Fin n), s.card = m ∧
      r = trace (A * selector s * B * selector s)} (value m A B initial) := by sorry

end OMA.S_mo_464110

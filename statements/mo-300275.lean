import Mathlib

/-!
# Partitions into an increasing number of perfect powers

Source: https://mathoverflow.net/questions/300275
Credit: @kent234535

The count is over multisets of positive bases, so order is immaterial.
For fixed exponent, the dyadic windows below give an explicit range
with both parameters tending to infinity and a uniform relative error
tending to zero.
-/

namespace OMA.S_mo_300275

def partitions (s n k : ℕ) :=
  {p : Multiset ℕ // p.card = k ∧ (∀ x ∈ p, 0 < x) ∧
    (p.map (fun x => x ^ s)).sum = n}

noncomputable def partitionCount (s n k : ℕ) : ℕ :=
  Nat.card (partitions s n k)

def paddingThreshold (s : ℕ) : ℕ :=
  (2 ^ s - 1) * ((2 ^ s - 1) ^ s - 1)

theorem main : ∀ s : ℕ, 1 ≤ s →
    (∃ v₀, ∀ v ≥ v₀, max s 5 ≤ v ∧
      (∃ n : ℕ, (2 ^ s) ^ (v ^ 2) ≤ n ∧ n < (2 ^ s) ^ ((v + 1) ^ 2)) ∧
      (∃ k : ℕ, (paddingThreshold s + 3 * 2 ^ s) * (v + 1) ^ 3 ≤ k ∧ k ≤ 2 ^ v)) ∧
    (∀ v n k : ℕ, max s 5 ≤ v →
      (2 ^ s) ^ (v ^ 2) ≤ n → n < (2 ^ s) ^ ((v + 1) ^ 2) →
      (paddingThreshold s + 3 * 2 ^ s) * (v + 1) ^ 3 ≤ k → k ≤ 2 ^ v →
      0 < partitionCount s n k ∧
      |Real.log (partitionCount s n k) - (k : ℝ) / s * Real.log n| ≤
        (8 / (v : ℝ)) * ((k : ℝ) / s * Real.log n)) := by
  sorry

end OMA.S_mo_300275

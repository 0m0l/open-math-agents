import Mathlib

/-!
# Asymptotic behavior of an alternating multidimensional harmonic sum series

Source: https://mathoverflow.net/questions/507471
Credit: @jordanwestfall87-coder

The interval endpoints are indexed by a natural number. As clarified in the
question, the inner sum runs over ordered tuples, counting each tuple once,
and the upper bound constrains the product of its entries.
-/

namespace OMA.S_mo_507471

open scoped BigOperators

def cutoff (x : ℕ) : ℕ := (x + 1) ^ 2

def tuples (x m : ℕ) : Finset (Fin (m - 1) → Fin (cutoff x + 1)) :=
  Finset.univ.filter fun k =>
    (∀ i, 2 ≤ (k i).val) ∧ (∏ i, (k i).val) ≤ cutoff x

def denominator (x m : ℕ) (k : Fin (m - 1) → Fin (cutoff x + 1)) : ℕ :=
  ∏ i, (k i).val

noncomputable def weightedSum (x : ℕ) (term : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 (Nat.log 2 (cutoff x)),
    ((-1 : ℝ) ^ m / (m : ℝ)) * ∑ k ∈ tuples x m, term (denominator x m k)

noncomputable def exactSum (x : ℕ) : ℝ :=
  (2 * (x : ℝ) + 1) - weightedSum x (fun d =>
    ((cutoff x / d : ℕ) : ℝ) - ((x ^ 2 / d : ℕ) : ℝ))

noncomputable def approximateSum (x : ℕ) : ℝ :=
  (2 * (x : ℝ) + 1) - weightedSum x (fun d =>
    (2 * (x : ℝ) + 1) / (d : ℝ))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop approximateSum
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) ∧
    (∀ x : ℕ, 0 < exactSum x) := by
  sorry

end OMA.S_mo_507471

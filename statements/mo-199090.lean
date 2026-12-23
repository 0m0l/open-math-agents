import Mathlib

/-!
# A joint saddle-point asymptotic for multipartitions

Source: https://mathoverflow.net/questions/199090
Credit: @romechenko

A multipartition is represented by the multiplicity of every positive part
size in each of the k components. The saddle is chosen from the exact
logarithmic derivative of the ordinary partition product. Uniformity is
joint as both k and n grow, with no restriction on their ratio.
-/

namespace OMA.S_mo_199090

open scoped BigOperators

noncomputable def multipartitions (k n : ℕ) : ℕ :=
  Nat.card {a : Fin k → Fin (n + 1) → Fin (n + 1) //
    (∑ c, ∑ j, (j.val + 1) * (a c j).val) = n}

noncomputable def partitionProduct (r : ℝ) : ℝ :=
  ∏' j : ℕ, (1 - r ^ (j + 1))⁻¹

noncomputable def meanSize (r : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) / (1 - r ^ (j + 1))

noncomputable def sizeVariance (r : ℝ) : ℝ :=
  ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2 * r ^ (j + 1)) / (1 - r ^ (j + 1)) ^ 2

def IsSaddle (k n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ (k : ℝ) * meanSize r = n

noncomputable def normalizedCount (k n : ℕ) (r : ℝ) : ℝ :=
  (multipartitions k n : ℝ) * r ^ n * Real.sqrt (2 * Real.pi * k * sizeVariance r) /
    (partitionProduct r) ^ k

theorem main :
    (∀ k n : ℕ, 0 < k → 0 < n → ∃! r : ℝ, IsSaddle k n r) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ k n : ℕ, N ≤ k → N ≤ n → ∀ r : ℝ, IsSaddle k n r →
        |normalizedCount k n r - 1| < ε) := by
  sorry

end OMA.S_mo_199090

import Mathlib

namespace OMA.S_mo_425677

/-- The q-Pochhammer symbol (x; q)_n = ∏_{i < n} (1 - x * q^i). -/
def qPoch {K : Type*} [CommRing K] (x q : K) (n : ℕ) : K :=
  ∏ i ∈ Finset.range n, (1 - x * q ^ i)

/-- Bailey's inversion theorem (the equivalence of the two definitions of a Bailey pair
`(α, β)` relative to `(a, q)`). -/
theorem main :
    ∀ {K : Type*} [Field K] (a q : K) (α β : ℕ → K),
      (∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) →
      (∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0) →
      ((∀ n : ℕ, β n = ∑ r ∈ Finset.range (n + 1),
          α r / (qPoch q q (n - r) * qPoch (a * q) q (n + r))) ↔
       (α 0 = β 0 ∧
        ∀ n : ℕ, 1 ≤ n →
          α n = (1 - a * q ^ (2 * n)) *
            ∑ j ∈ Finset.range (n + 1),
              qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) *
                q ^ ((n - j).choose 2) * β j / qPoch q q (n - j))) := by
  sorry

end OMA.S_mo_425677

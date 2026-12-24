import Mathlib

/-!
LeftToSolve finance-worst-subset-variance
Source: https://arxiv.org/abs/2204.11438
Credit: @asieke
-/

namespace OMA.S_finance_worst_subset_variance

/-- The real symmetric positive semidefinite `n × n` matrices with diagonal `σ i ^ 2`. -/
def admissible {n : ℕ} (σ : Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {S | S.PosSemidef ∧ ∀ i, S i i = σ i ^ 2}

/-- The largest value of `∑ i ∈ K, ∑ j ∈ K, S i j` over all subsets `K` of the indices
(the empty set included). -/
noncomputable def worstSubsetVariance {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Finset (Fin n))).sup' Finset.univ_nonempty
    (fun K => ∑ i ∈ K, ∑ j ∈ K, S i j)

/-- For all `n ≥ 4` and positive `σ`, some admissible matrix with nonpositive off-diagonal
entries minimises the worst subset variance over all admissible matrices. -/
theorem main : ∀ n : ℕ, 4 ≤ n → ∀ σ : Fin n → ℝ, (∀ i, 0 < σ i) →
    ∃ S ∈ admissible σ, (∀ i j, i ≠ j → S i j ≤ 0) ∧
      ∀ T ∈ admissible σ, worstSubsetVariance S ≤ worstSubsetVariance T := by
  sorry

end OMA.S_finance_worst_subset_variance

import OMAStatements.S_arxiv_1803_02515

-- Reduction arxiv-1803.02515.R1 of Staircases to analytic sum-sides for many new integer partition identities of Rogers-Ramanujan type
-- Credit: @fsoad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_1803_02515_R1

open OMA.S_arxiv_1803_02515

/-- Identity 1 (A9^(2) Section 3.1): sum-side and product-side counts agree. -/
def H1 : Prop :=
  ∀ n : ℕ, countPartitions n sumCond1 = countPartitions n prodCond1

/-- Identity 2: sum-side and product-side counts agree. -/
def H2 : Prop :=
  ∀ n : ℕ, countPartitions n sumCond2 = countPartitions n prodCond2

/-- Identity 3: sum-side and product-side counts agree. -/
def H3 : Prop :=
  ∀ n : ℕ, countPartitions n sumCond3 = countPartitions n prodCond3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1803_02515.main := by
  intro h1 h2 h3 n
  exact ⟨h1 n, h2 n, h3 n⟩

end OMA.R_arxiv_1803_02515_R1

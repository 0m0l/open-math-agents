import OMAStatements.S_arxiv_2505_02767

/-!
# Conjunction split of `arxiv-2505.02767`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2505_02767_R1

open Polynomial Finset
open OMA.S_arxiv_2505_02767

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ m n : ℕ, 1 ≤ m →
      (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : ℤ[X]) ^ m * (n.choose j : ℤ[X]) ^ m * ((i + j).choose i : ℤ[X]) *
            X ^ (i + j))) =
        ∑ k ∈ range (n + 1), (n.choose k : ℤ[X]) ^ 2 * X ^ (2 * k) *
          (∑ j ∈ range (n - k + 1),
            (n.choose (j + k) : ℤ[X]) ^ (m - 1) * ((n - k).choose j : ℤ[X]) * X ^ j) ^ 2)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ n : ℕ,
      (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : ℤ[X]) ^ 0 * (n.choose j : ℤ[X]) ^ 0 * ((i + j).choose i : ℤ[X]) *
            X ^ (i + j))) =
        ∑ k ∈ range (n + 1), X ^ (2 * k) *
          (∑ j ∈ range (n - k + 1), ((j + k).choose k : ℤ[X]) * X ^ j) ^ 2)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (∀ n : ℕ,
      (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : ℤ[X]) ^ 1 * (n.choose j : ℤ[X]) ^ 1 * ((i + j).choose i : ℤ[X]) *
            X ^ (i + j))) =
        ∑ k ∈ range (n + 1), (n.choose k : ℤ[X]) ^ 2 * X ^ (2 * k) * (1 + X) ^ (2 * (n - k)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2505_02767.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_arxiv_2505_02767_R1

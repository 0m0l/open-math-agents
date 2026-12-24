import OMAStatements.S_arxiv_2404_01508

/-!
# Conjunction split of `arxiv-2404.01508`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2404_01508_R1

open OMA.S_arxiv_2404_01508

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ n : ℕ, Odd n → 5 ≤ n → ¬ 3 ∣ n → n ^ 2 ≡ 1 [MOD 24])

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ p d : ℕ, 0 < p → 0 < d →
      (HasTypeBSolution p d ↔
        ∃ n : ℕ, 0 < n ∧ ((4 * d * n : ℤ) - 1) ∣ ((p : ℤ) + n)))

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (∀ N : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ i < N, EgyptianOrder3 (m + i))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2404_01508.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_arxiv_2404_01508_R1

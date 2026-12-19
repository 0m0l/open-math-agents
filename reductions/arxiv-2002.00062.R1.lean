import OMAStatements.S_arxiv_2002_00062

/-!
# Conjunction split of `arxiv-2002.00062`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2002_00062_R1

open OMA.S_arxiv_2002_00062

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (n k : ℕ), 1 ≤ n → k ≤ 2 ^ n → ∀ r : Fin k → ℝ, (∀ i, 0 < r i) →
      ∃ f : Option (Fin k) → (Fin n → ℝ), ∀ p q, dist (f p) (f q) = starDist r p q)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → ∀ f : V → (Fin n → ℝ), (∀ u v, dist (f u) (f v) = G.dist u v) →
      (Finset.univ.filter (fun v => G.degree v = 1)).card ≤ 2 ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2002_00062.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2002_00062_R1

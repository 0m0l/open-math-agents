import OMAStatements.S_arxiv_2610_34808

/-!
# Conjunction split of `arxiv-2610.34808`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2610_34808_R1

open OMA.S_arxiv_2610_34808

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ q : ℕ, q.Prime → q ≠ 2 → ∀ s ≥ 3,
      (∀ n : ℕ, n.totient = 2^s*q ↔ Generated q s 1 n) ∧
      (∀ n : ℕ, n.totient = 2^s*q →
        ∃ m : ℕ, m ≠ n ∧ m.totient = n.totient) ∧
      (∀ n : ℕ, n.totient = 2^s*q → ∃ t ≥ 3, ∃ x y z : ℕ,
        x<y ∧ y<z ∧ x.totient=2^t*q ∧ y.totient=2^t*q ∧ z.totient=2^t*q))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  {q : ℕ | q.Prime ∧ q % 560403480 = 420381167}.Infinite

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (∀ q : ℕ, q.Prime → q % 560403480 = 420381167 → ∀ s ≥ 3,
      ∀ n : ℕ, n.totient ≠ 2^s*q)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_34808.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_arxiv_2610_34808_R1

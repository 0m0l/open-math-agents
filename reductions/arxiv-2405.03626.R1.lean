import OMAStatements.S_arxiv_2405_03626

/-!
# Conjunction split of `arxiv-2405.03626`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2405_03626_R1

open OMA.S_arxiv_2405_03626

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (m : ℤ) (N : ℕ), 4 ≤ N → ∀ a b c d : ℂ,
      (Matrix.of fun j k : Fin N =>
        a + b * L p (m + j) + c * L p (m + k) + d * L p ((m + j) * (m + k))).det = 0)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (m : ℕ) (a b : Fin m → ℤ) (c : Fin m → ℂ) (n : ℕ),
      1 ≤ n → n ≤ p - 1 → ∀ x : ℂ,
      (Matrix.of fun j k : Fin (n + 1) =>
        (∑ i, c i * L p (a i * j + b i * k)) + L p ((j : ℤ) * k) * x).det =
      (Matrix.of fun j k : Fin (n + 1) => ∑ i, c i * L p (a i * j + b i * k)).det)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_03626.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2405_03626_R1

import Mathlib

/-!
# Deciding whether an affine closure contains an infinite arithmetic progression

Source: https://mathoverflow.net/questions/403416
Credit: @sjortiz

The author's added constraint is that each multiplier is a power of two and
each offset is smaller than its multiplier. Lists encode the finite input
sets, with membership independent of order and repetitions.
-/

namespace OMA.S_mo_403416

/-- Stage zero contains the bases. Each subsequent stage also applies every
affine rule `(m, a)` to each number in the preceding stage. -/
def stage (bases : List ℕ) (rules : List (ℕ × ℕ)) : ℕ → Set ℕ
  | 0 => {x | x ∈ bases}
  | k + 1 =>
    stage bases rules k ∪
      {y | ∃ x ∈ stage bases rules k, ∃ r ∈ rules, y = x * r.1 + r.2}

/-- The union of all stages contains a progression with positive common difference. -/
def HasInfiniteProgression (bases : List ℕ) (rules : List (ℕ × ℕ)) : Prop :=
  ∃ start step : ℕ, 0 < step ∧
    ∀ j : ℕ, start + j * step ∈ ⋃ k : ℕ, stage bases rules k

theorem main :
    ∃ (decider : List ℕ → List (ℕ × ℕ) → Bool), Computable₂ decider ∧
      ∀ (bases : List ℕ) (rules : List (ℕ × ℕ)),
        (∀ r ∈ rules, (∃ k : ℕ, r.1 = 2 ^ k) ∧ r.2 < r.1) →
          (decider bases rules = true ↔ HasInfiniteProgression bases rules) := by
  sorry

end OMA.S_mo_403416

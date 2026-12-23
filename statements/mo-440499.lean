import Mathlib

/-!
# Symmetric chains for the weight order

Source: https://mathoverflow.net/questions/440499
Credit: @kent234535

This answers the explicit construction question for the weight order,
where distinct tableaux of the same weight are incomparable and every
tableau of smaller weight precedes every tableau of larger weight.
Use ranks equal to the weights minus the minimum weight. The symmetric
unimodal rank counts are the inputs already given in the question.
Number the tableaux of each rank, for instance by lexicographic order,
and place equally numbered tableaux in the same chain.
-/

namespace OMA.S_mo_440499

def RankFiber {T : Type} (rank : T → ℕ) (j : ℕ) := {t : T // rank t = j}

def number {T : Type} {rank : T → ℕ} {a : ℕ → ℕ}
    (order : ∀ j, RankFiber rank j ≃ Fin (a j)) (t : T) : ℕ :=
  (order (rank t) ⟨t, rfl⟩).val

theorem main : ∀ (T : Type) (rank : T → ℕ) (a : ℕ → ℕ) (D : ℕ)
    (order : ∀ j, RankFiber rank j ≃ Fin (a j)),
    (∀ t, rank t ≤ D) →
    (∀ j ≤ D, a j = a (D - j)) →
    (∀ i j, i ≤ j → j ≤ D / 2 → a i ≤ a j) →
    (∀ t u, rank t = rank u → number order t = number order u → t = u) ∧
    (∀ b < a (D / 2), ∃ l ≤ D / 2, ∀ j,
      (∃ t, rank t = j ∧ number order t = b) ↔ l ≤ j ∧ j ≤ D - l) ∧
    (∀ t, number order t < a (D / 2)) := by
  sorry

end OMA.S_mo_440499

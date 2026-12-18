import OMAStatements.S_mo_198407

/-!
# Conjunction split of `mo-198407`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_198407_R1

open Matrix
open OMA.S_mo_198407

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (n : ℕ) (M Q : Mat n), binary M → (balanced M Q ↔
      binary Q ∧ (∀ i j, Q i j ≤ M i j) ∧
      Nonempty (LinearMap.range Q.mulVecLin ≃ₗ[ℝ] LinearMap.range (M-Q).mulVecLin)))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (n : ℕ) (Q : Mat n), balanced 1 Q ↔
      ∃ s : Finset (Fin n), Q = selectDiag s ∧ 2 * s.card = n)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (∀ n : ℕ, Odd n → ¬ ∃ Q : Mat n, balanced 1 Q)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_198407.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_198407_R1

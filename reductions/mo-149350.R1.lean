import OMAStatements.S_mo_149350

/-!
# Conjunction split of `mo-149350`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_149350_R1

open Matrix Finset Set
open OMA.S_mo_149350

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (R : Type) [Fintype R] (A B : R → Fin 2 → ℝ),
      IsLeast {c : ℝ | ∃ M : Mat (Fin 2), orth M ∧ cost A B M = c}
        (min (planeEigen A B 1) (planeEigen A B (-1))))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (v m : ℕ) (edges : Edges v m), (∀ r, Function.Injective (edges r)) →
      (∀ r i, (dataA v m r i = 0 ∨ dataA v m r i = 1) ∧
        (dataB edges r i = 0 ∨ dataB edges r i = 1)) ∧
      (twoColorable edges → ∃ M : Mat (Index v m), orth M ∧ cost (dataA v m) (dataB edges) M = 0) ∧
      (¬twoColorable edges → ∀ M : Mat (Index v m), orth M →
        (tolerance (Index v m))^2 ≤ cost (dataA v m) (dataB edges) M))

theorem main : H1 → H2 → type_of% @OMA.S_mo_149350.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_149350_R1

import OMAStatements.S_mo_162399

/-!
# Conjunction split of `mo-162399`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_162399_R1

open scoped Matrix
open OMA.S_mo_162399

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ t : ℂ, (transfer t).det = 1)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ ts : List ℂ, ts ≠ [] → (∀ t ∈ ts, 2 < ‖t‖) →
      2 < ‖(transferProduct ts).trace‖)

theorem main : H1 → H2 → type_of% @OMA.S_mo_162399.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_162399_R1

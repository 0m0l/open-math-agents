import OMAStatements.S_mo_105657

/-!
# Conjunction split of `mo-105657`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_105657_R1

open Finset
open OMA.S_mo_105657

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ r n : ℕ, rBell r n =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) * rBell (r + 1) k)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ n : ℕ, (n.bell : ℤ) =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) *
        ((k + 1).bell : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_105657.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_105657_R1

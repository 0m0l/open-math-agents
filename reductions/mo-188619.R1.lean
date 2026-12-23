import OMAStatements.S_mo_188619

/-!
# Conjunction split of `mo-188619`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_188619_R1

open OMA.S_mo_188619

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ p : ℚ × ℚ, p.1^2 + p.2^2 = 1 ↔ ∃! t : Option ℚ, rationalStereographic t = p)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ t : Option ℚ, gaussianRepresentative t ≠ 0 ∧
      complexPoint (rationalStereographic t) = gaussianRepresentative t / star (gaussianRepresentative t))

theorem main : H1 → H2 → type_of% @OMA.S_mo_188619.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_188619_R1

import OMAStatements.S_mo_20466

/-!
# Conjunction split of `mo-20466`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_20466_R1

open Set
open OMA.S_mo_20466

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∃ K : Set ((ℝ × ℝ) × ℝ), K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      ¬ HasSection K Prod.fst)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ n : ℕ, ∀ S : Set (Fin n → ℝ), S.Nonempty → IsCompact S → Convex ℝ S →
      ∀ f : (Fin n → ℝ) →L[ℝ] ℝ, HasSection S f)

theorem main : H1 → H2 → type_of% @OMA.S_mo_20466.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_20466_R1

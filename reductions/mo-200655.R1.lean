import OMAStatements.S_mo_200655

/-!
# Conjunction split of `mo-200655`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_200655_R1

open Filter Set
open OMA.S_mo_200655

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ f : ℝ → ℝ,
      (∃ g, TendstoUniformlyOn (partialSum f) g atTop (Ioi 0)) ↔
        ∀ x > 0, f x = 0)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ μ : ℝ, 0 < μ →
      (∀ x > 0, Summable (fun k : ℕ => gaussianDifference μ (((k : ℝ) + 1) * x))) ∧
      ((∃ g, TendstoUniformlyOn (partialSum (gaussianDifference μ)) g atTop (Ioi 0)) ↔
        μ = 1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_200655.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_200655_R1

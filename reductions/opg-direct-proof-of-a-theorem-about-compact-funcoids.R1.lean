import OMAStatements.S_opg_direct_proof_of_a_theorem_about_compact_funcoids

/-!
# Conjunction split of `opg-direct-proof-of-a-theorem-about-compact-funcoids`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_opg_direct_proof_of_a_theorem_about_compact_funcoids_R1

open OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A)),
      IsFuncoid δ → T1Separable δ → Compact δ →
      Filter.principal (diag A) ≤ g → rldInv g = g → rldComp g g ≤ g →
      fcdOfRld g = δ → g = diagImage δ)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A)),
      IsFuncoid δ → T1Separable δ → Compact δ → FcdReflexive δ → FcdSymmetric δ →
      fcdOfRld g = δ → rldComp g (rldInv g) ≤ g → g = diagImage δ)

theorem main : H1 → H2 → type_of% @OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_opg_direct_proof_of_a_theorem_about_compact_funcoids_R1

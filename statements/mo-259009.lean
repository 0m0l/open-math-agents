import Mathlib
/-! # Existence of any strong form of Folner condition for elementary amenable groups
https://mathoverflow.net/questions/259009

The size-bound variant: any finite-valued bound independent of the test set forces finiteness (hence virtual solvability).
-/
namespace OMA.S_mo_259009
open scoped symmDiff
noncomputable def UniformBound (G : Type*) [Group G] [DecidableEq G] (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : Finset G, ∃ F : Finset G, F.Nonempty ∧ (F.card : ℝ) ≤ f ε ∧
    ∀ g ∈ A, (((F.image (g * ·)) ∆ F).card : ℝ) ≤ ε * F.card

theorem main : ∀ (G : Type*) [Group G] [DecidableEq G] (f : ℝ → ℝ),
    (∀ ε > 0, 0 < f ε) → UniformBound G f → Finite G ∧ ∃ H : Subgroup G, H.FiniteIndex ∧ IsSolvable H := by sorry
end OMA.S_mo_259009

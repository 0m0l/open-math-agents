import OMAStatements.S_mo_242299
import Mathlib

/-!
# Reduction of MathOverflow 242299 (is every subgroup interval [H, G] at most a subgroup lattice?)

If `H` is normal in `G`, the correspondence theorem identifies the interval `[H, G]` with the
subgroup lattice of the quotient `G / H`, a group of order `|G : H|`. `H1` is this case.

`H2` is the remaining case: non-normal `H`. This is where the question lives (intervals in
non-normal position, as in the Pálfy–Pudlák problem on finite lattices as intervals); it is open.
-/

namespace OMA.R_mo_242299_R1

/-- The normal case, by the correspondence theorem. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H.Normal →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

/-- The open case: subgroups that are not normal. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), ¬ H.Normal →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_242299.main := by
  intro h1 h2 G _ _ H
  by_cases h : H.Normal
  · exact h1 G H h
  · exact h2 G H h

end OMA.R_mo_242299_R1

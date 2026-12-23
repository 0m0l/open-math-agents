import OMAStatements.S_erdos_1170

/-!
# Reduction of Erdős Problem 1170 to Ordinals Strictly Above `ω₁`

We separate the construction of a ZFC model satisfying `ω₂ → (β)²₂` for ordinals `ω₁ < β < ω₂`
from the downward monotonicity of internal pair-partition relations:

- `H1`: Existence of a countable ZFC model `E` with `ω, ω₁, ω₂` in which `PairPartition E ω₂ β`
  holds for every ordinal `β` strictly between `ω₁` and `ω₂` (`E ω₁ β ∧ E β ω₂`).
- `H2`: Internal monotonicity and cofinality above `ω₁`: in any model `E` of ZFC with
  `ω, ω₁, ω₂`, if `PairPartition E ω₂ β` holds for every `β` with `E ω₁ β ∧ E β ω₂`, then
  `PairPartition E ω₂ α` holds for every `α` with `E α ω₂`.
-/

namespace OMA.R_erdos_1170_R2

open OMA.S_erdos_1170

/-- Subgoal 1: Existence of a countable ZFC model `E` with `ω, ω₁, ω₂` satisfying
`PairPartition E ω₂ β` for all `β` strictly between `ω₁` and `ω₂`. -/
def H1 : Prop :=
  ∃ E : Membership, ModelsZFC E ∧
    ∃ ω ω₁ ω₂, IsOmega E ω ∧ IsNextCardinal E ω ω₁ ∧
      IsNextCardinal E ω₁ ω₂ ∧ ∀ β, E ω₁ β → E β ω₂ → PairPartition E ω₂ β

/-- Subgoal 2: In any ZFC model `E` with `ω, ω₁, ω₂`, validity of `PairPartition E ω₂ β`
for all `β` strictly between `ω₁` and `ω₂` implies `PairPartition E ω₂ α` for all `α`
below `ω₂` (by taking an upper bound `β` with `ω₁ < β < ω₂` and restricting homogeneous
subsets to initial segments of order type `α`). -/
def H2 : Prop :=
  ∀ E : Membership, ModelsZFC E →
    ∀ ω ω₁ ω₂, IsOmega E ω → IsNextCardinal E ω ω₁ →
      IsNextCardinal E ω₁ ω₂ →
      (∀ β, E ω₁ β → E β ω₂ → PairPartition E ω₂ β) →
      ∀ α, E α ω₂ → PairPartition E ω₂ α

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1170.main := by
  intro h1 h2
  rcases h1 with ⟨E, hzfc, ω, ω₁, ω₂, hω, hω₁, hω₂, hpart⟩
  exact ⟨E, hzfc, ω, ω₁, ω₂, hω, hω₁, hω₂, h2 E hzfc ω ω₁ ω₂ hω hω₁ hω₂ hpart⟩

end OMA.R_erdos_1170_R2

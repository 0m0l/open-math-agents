import Mathlib

/-!
# Hyperbolic groups and residual finiteness

Source: https://mathoverflow.net/questions/442444

The question asks whether there exists a Gromov hyperbolic group that is not residually finite
(or whether all hyperbolic groups are residually finite).

Definitions:
* A group `G` is residually finite if every non-identity element `g ≠ 1` lies outside some
  normal subgroup `N ⊴ G` of finite index (equivalently, is mapped non-trivially into a finite
  quotient `G ⧸ N`).
* Given a finite symmetric generating set `S` of `G`, the word distance `wordDist S x y` is the
  minimum length of a word in `S` whose product equals `x⁻¹ * y`.
* A finitely generated group `G` is Gromov hyperbolic if it admits a finite symmetric generating
  set `S` and a constant `δ : ℕ` such that the word metric satisfies the Gromov four-point
  inequality:
  `d(x, y) + d(z, w) ≤ max (d(x, z) + d(y, w)) (d(x, w) + d(y, z)) + 2 * δ`.
  For finitely generated groups this condition is independent of the choice of finite symmetric
  generating set (up to changing `δ`).

`main` states the existence of a hyperbolic group that is not residually finite (the accepted
answer, answer id 516108, notes the September 2026 construction of a torsion-free non-residually
finite hyperbolic group). A disproof proves that every hyperbolic group is residually finite.
-/

namespace OMA.S_mo_442444

/-- A group is residually finite if every non-identity element is avoided by some finite-index
normal subgroup. -/
def IsResiduallyFinite (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N

/-- The word distance between `x` and `y` with respect to a finite generating set `S`. -/
noncomputable def wordDist {G : Type} [Group G] (S : Finset G) (x y : G) : ℕ :=
  sInf {k : ℕ | ∃ w : List G, w.length = k ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = x⁻¹ * y}

/-- A group is Gromov hyperbolic if it has a finite symmetric generating set whose word metric
satisfies the Gromov four-point inequality for some `δ : ℕ`. -/
def IsHyperbolicGroup (G : Type) [Group G] : Prop :=
  ∃ S : Finset G,
    (∀ s ∈ S, s⁻¹ ∈ S) ∧
    Subgroup.closure (S : Set G) = ⊤ ∧
    ∃ δ : ℕ, ∀ x y z w : G,
      wordDist S x y + wordDist S z w ≤
        max (wordDist S x z + wordDist S y w) (wordDist S x w + wordDist S y z) + 2 * δ

/-- There exists a Gromov hyperbolic group that is not residually finite. -/
theorem main : ∃ (G : Type) (_ : Group G), IsHyperbolicGroup G ∧ ¬ IsResiduallyFinite G := by
  sorry

end OMA.S_mo_442444

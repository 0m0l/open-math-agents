import Mathlib

/-!
Source: https://mathoverflow.net/questions/355653

The question asks whether a normal cover of the total space of a principal bundle has
a compatible principal bundle structure, with normal covers of the original structure
group and base. The lifted action commutes with the map of total spaces via the covering
homomorphism on structure groups, and the square of bundle projections commutes.

A normal cover is a surjective covering map whose deck homeomorphisms act transitively
on each fiber. Principal bundles use left actions. They are expressed using continuous
local sections and a continuous, uniquely determined group element between any two
points in a common fiber. Together these give the usual equivariant local trivializations.

MathOverflow has a partial answer giving sufficient conditions and a lifting obstruction.

The statement is false. Let the group of order two act freely on the three-torus by
swapping the first two circles and translating the third by a half turn, and take the
normal double cover of the torus that doubles the first circle. A lift of the generator
covering the swap would give a continuous section of the circle doubling map, which
does not exist.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_355653

/-- A regular covering in terms of its deck homeomorphisms. -/
def NormalCover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : X → Y) : Prop :=
  IsCoveringMap p ∧ Function.Surjective p ∧
    ∀ x y, p x = p y → ∃ d : X ≃ₜ X, (∀ z, p (d z) = p z) ∧ d x = y

/-- A locally trivial principal bundle, using local sections and continuous division. -/
def Principal {G E B : Type} [Group G] [TopologicalSpace G] [TopologicalSpace E]
    [TopologicalSpace B] [MulAction G E] (p : E → B) : Prop :=
  Continuous p ∧ ContinuousSMul G E ∧ (∀ (g : G) e, p (g • e) = p e) ∧
    (∀ b, ∃ (U : Set B) (_ : IsOpen U) (_ : b ∈ U) (s : U → E),
      Continuous s ∧ ∀ x, p (s x) = x.val) ∧
    ∃ d : {z : E × E // p z.1 = p z.2} → G, Continuous d ∧
      ∀ z (g : G), g • z.val.2 = z.val.1 ↔ d z = g

theorem main : ∀ (G E B E' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E'] [MulAction G E]
    (p : E → B) (r : E' → E), Principal (G := G) p → NormalCover r →
    ∃ (G' B' : Type) (_ : Group G') (_ : TopologicalSpace G') (_ : IsTopologicalGroup G')
      (_ : TopologicalSpace B') (_ : MulAction G' E')
      (p' : E' → B') (qG : G' →* G) (qB : B' → B),
      Principal (G := G') p' ∧ NormalCover qG ∧ NormalCover qB ∧
      (∀ e, qB (p' e) = p (r e)) ∧ (∀ g e, r (g • e) = qG g • r e) := by
  sorry

end OMA.S_mo_355653

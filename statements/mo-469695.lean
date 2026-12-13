import Mathlib

/-!
# Restriction in Cassels' Lemma 5.1

Source: https://mathoverflow.net/questions/469695

The asserted isomorphism fails over the rational numbers with coefficients
in a two-dimensional vector space over the field with two elements. In this
example the faithful action quotient has order three, so its 2-Sylow is
trivial and the subgroup in Cassels' argument is the action kernel.
-/

namespace OMA.S_mo_469695

abbrev E := (algebraicClosure ℚ ℂ : Type)
abbrev G := E ≃ₐ[ℚ] E
abbrev A := ZMod 2 × ZMod 2
abbrev CoeffAut := Multiplicative (AddAut A)

instance : TopologicalSpace CoeffAut := ⊥
instance : DiscreteTopology CoeffAut := ⟨rfl⟩
instance : TopologicalSpace A := ⊥
instance : DiscreteTopology A := ⟨rfl⟩

/-- Continuous inhomogeneous normalized two-cocycles for the given action. -/
structure Cocycles (H : Type) [Group H] [TopologicalSpace H] (ρ : H →* CoeffAut) where
  value : H × H → A
  continuous_value : Continuous value
  one_left : ∀ x : H, value (1, x) = 0
  one_right : ∀ x : H, value (x, 1) = 0
  law : ∀ x y z : H,
    value (x * y, z) + value (x, y) = (ρ x).toAdd (value (y, z)) + value (x, y * z)

/-- A class is in the restriction image if its cocycle differs from a
restriction by a continuous normalized coboundary on the action kernel. -/
def InRestrictionImage (ρ : G →* CoeffAut)
    (z : Cocycles ρ.ker (ρ.comp ρ.ker.subtype)) : Prop :=
  ∃ f : Cocycles G ρ, ∃ b : ρ.ker → A, Continuous b ∧ b 1 = 0 ∧
    ∀ x y : ρ.ker, z.value (x, y) = f.value (x, y) + (b x + b y - b (x * y))

def Counterexample : Prop :=
  ∃ ρ : G →* CoeffAut, Continuous ρ ∧ ρ.ker.index = 3 ∧
    ∃ z : Cocycles ρ.ker (ρ.comp ρ.ker.subtype), ¬ InRestrictionImage ρ z

theorem main : Counterexample := by sorry

end OMA.S_mo_469695

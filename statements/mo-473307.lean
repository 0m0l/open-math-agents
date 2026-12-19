import Mathlib

open Set Filter Topology
open scoped ContDiff

/-!
# Orbit closures that form a topological but nowhere smooth foliation

Source: https://mathoverflow.net/questions/473307

This answers the main existence question by a smooth cylinder diffeomorphism.
The conjugating homeomorphism identifies the closures of the forward orbits
with the horizontal circle foliation. The absence of nonconstant C¹ arcs
in a leaf, tested in covering charts, rules out a smooth foliation on
every nonempty open subset, including an open dense one.
-/

namespace OMA.S_mo_473307

abbrev Base := AddCircle (1 : ℝ)
abbrev Cylinder := Base × ℝ

def cover (p : ℝ × ℝ) : Cylinder := (p.1, p.2)

/-- Smoothness in the ordinary quotient charts of the cylinder. -/
def SmoothLift (F : Cylinder → Cylinder) : Prop :=
  ∃ L : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ L ∧ ∀ z, cover (L z) = F (cover z)

/-- The recurrence and initial condition determine the forward orbit of a homeomorphism. -/
def IsOrbit (F : Cylinder ≃ₜ Cylinder) (p : Cylinder) (o : ℕ → Cylinder) : Prop :=
  o 0 = p ∧ ∀ n, F (o n) = o (n + 1)

/-- A genuine smooth plaque would give a nonconstant smooth arc in covering coordinates. -/
def NoSmoothArc (s : Set Cylinder) : Prop :=
  ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ), ContDiffOn ℝ 1 γ (Ioo a b) →
    MapsTo (cover ∘ γ) (Ioo a b) s →
    ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, γ t = γ u

def Target : Prop :=
  ∃ F H : Cylinder ≃ₜ Cylinder, SmoothLift F ∧ SmoothLift F.symm ∧
    ∀ p : Cylinder, ∃ o : ℕ → Cylinder, IsOrbit F p o ∧
      closure (range o) = H '' (univ ×ˢ {(H.symm p).2}) ∧
      NoSmoothArc (closure (range o))

theorem main : Target := by
  sorry

end OMA.S_mo_473307

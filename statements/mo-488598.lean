import Mathlib

/-!
# Holomorphic disks with boundary on a generator of a complex torus

Source: https://mathoverflow.net/questions/488598

The question asks for a boundary version of the local branching lemma, and explicitly
allows the case of a disk in a closed genus-one Riemann surface with boundary on an
embedded circle representing one of the two homology generators. In this case every
such disk is constant, so there are no nonconstant disks to which the lemma applies.

A complex torus is presented as ℂ modulo its period lattice Γ. Scale the generator's
period to 1. The lifted parametrization γ of the boundary circle then satisfies
γ(t + 1) = γ(t) + 1, and its projected image is the given circle. The inverse image
of the circle is locally a real line in a chart, using the topological consequence
of being a smooth embedded circle. The proof works for any discrete Γ containing
the specified period and requires only this local flatness.

The disk is the closed unit disk. The map is continuous on the closed disk and
holomorphic on its interior, expressed in the local complex coordinates of the
quotient by translations. Values of the map outside the closed disk play no role.
-/

namespace OMA.S_mo_488598

open Set Metric

/-- Local charts in which an embedded curve is the real diameter. -/
def LocallyFlat (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∃ e : OpenPartialHomeomorph ℂ ℂ,
    z ∈ e.source ∧ e.target = ball 0 1 ∧
    ∀ w ∈ e.source, w ∈ S ↔ (e w).im = 0

/-- Holomorphicity on an open set in the local coordinates of the quotient. -/
def HolomorphicOnQuotient {Γ : AddSubgroup ℂ} (u : ℂ → ℂ ⧸ Γ) (D : Set ℂ) : Prop :=
  ∀ z ∈ D, ∃ (V : Set ℂ) (g : ℂ → ℂ), IsOpen V ∧ z ∈ V ∧ V ⊆ D ∧
    AnalyticOnNhd ℂ g V ∧ ∀ w ∈ V, QuotientAddGroup.mk (s := Γ) (g w) = u w

theorem main :
    ∀ (Γ : AddSubgroup ℂ) (hΓ : IsDiscrete (Γ : Set ℂ)) (hperiod : (1 : ℂ) ∈ Γ)
    (γ : C(ℝ, ℂ)) (hγ : ∀ t, γ (t + 1) = γ t + 1)
    (hflat : LocallyFlat
      ((QuotientAddGroup.mk (s := Γ)) ⁻¹' (QuotientAddGroup.mk '' range γ)))
    (u : ℂ → ℂ ⧸ Γ) (hu : ContinuousOn u (closedBall 0 1))
    (hhol : HolomorphicOnQuotient u (ball 0 1))
    (hboundary : MapsTo u (sphere 0 1) (QuotientAddGroup.mk '' range γ)),
    ∀ z ∈ closedBall (0 : ℂ) 1, u z = u 0 := by
  sorry

end OMA.S_mo_488598

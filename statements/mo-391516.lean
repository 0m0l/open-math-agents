import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic.Ring

/-!
# Degree of a finite self-map on a rigid Calabi-Yau threefold (MO 391516)

Work over the complex numbers. Use a nowhere vanishing volume form Ω to
write f*Ω = J Ω. Hence J is a global holomorphic function; generic
separability of a dominant finite map gives at least one point with
J nonzero. The inverse function theorem supplies a local chart wherever
this determinant does not vanish. We deduce the covering property here.

A compact smooth manifold has a finite triangulation. For a covering,
each open cell lifts to one cell per sheet since it is contractible.
This is recorded by bijections on the sets of cells, with d the cardinal
of the generic fibre. Euler–Poincaré identifies alternating cell counts
of either decomposition of X with alternating Betti numbers. We do not
assume that degree times the Euler number equals the Euler number.

The Betti numbers have the usual Calabi-Yau shape by Hodge symmetry
and Poincaré duality. Contraction with Ω identifies the deformation
space with H^(2,1); rigidity makes its dimension g zero. Projectivity
gives a nonzero Kähler class, so h = h^(1,1) is positive.
-/

open scoped Manifold

namespace OMA.S_mo_391516

def alt (c : Fin 7 → ℕ) : ℤ :=
  (c 0 : ℤ) - c 1 + c 2 - c 3 + c 4 - c 5 + c 6

def bettiEuler (h g : ℕ) : ℤ :=
  1 + (h : ℤ) - (2 + 2 * (g : ℤ)) + h + 1

theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace (Fin 3 → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 X]
    (f : X → X) (J : X → ℂ) (d h g : ℕ),
    MDifferentiable 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ) J →
    (∃ x, J x ≠ 0) →
    (∀ x, J x ≠ 0 → ∃ e : OpenPartialHomeomorph X X, x ∈ e.source ∧ f = e) →
    0 < h → g = 0 →
    (IsCoveringMap f → ∃ c l : Fin 7 → ℕ,
      alt c = bettiEuler h g ∧ alt l = bettiEuler h g ∧
      ∀ i, Nonempty (Fin (l i) ≃ Fin (c i) × Fin d)) →
    IsCoveringMap f ∧ d = 1 := by
  sorry

end OMA.S_mo_391516

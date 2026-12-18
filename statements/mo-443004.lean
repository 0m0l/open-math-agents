import Mathlib

/-!
# An obstruction to integrating the full Poisson algebra on a noncompact manifold

Source: https://mathoverflow.net/questions/443004

This refutes the unrestricted proposal in the post that the full Hamiltonian
infinitesimal action in (a) admits integration as in (b). The counterexample
uses the standard symplectic plane and the simply connected source group ℝ.
The map from its abelian Lie algebra sends 1 to the displayed smooth bounded
Hamiltonian or its class modulo constants. The bracket of any two multiples
of a single Hamiltonian is zero, and adding constants leaves its field unchanged.

A smooth homomorphism from ℝ to the proposed subgroup, with smooth evaluation,
would give the one-parameter symplectic action below and have the specified
generator. Its existence is disproved even for a bounded Hamiltonian.
-/

namespace OMA.S_mo_443004

open scoped ContDiff

abbrev Plane := ℝ × ℝ

/-- The standard symplectic form, evaluated on two tangent vectors. -/
def omega (v w : Plane) : ℝ := v.1 * w.2 - v.2 * w.1

/-- Hamilton's equations in standard coordinates, with `ι_X ω = dH`. -/
noncomputable def hamiltonianField (H : Plane → ℝ) (p : Plane) : Plane :=
  (deriv (fun y => H (p.1, y)) p.2, -deriv (fun x => H (x, p.2)) p.1)

structure OneParameterSymplecticAction (F : ℝ → Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  identity : ∀ p, F 0 p = p
  add : ∀ s t p, F (s + t) p = F s (F t p)
  preserve : ∀ t p v w,
    omega (fderiv ℝ (F t) p v) (fderiv ℝ (F t) p w) = omega v w

def Generates (F : ℝ → Plane → Plane) (H : Plane → ℝ) : Prop :=
  ∀ p : Plane,
    HasDerivAt (fun t => (F t p).1) (hamiltonianField H p).1 0 ∧
    HasDerivAt (fun t => (F t p).2) (hamiltonianField H p).2 0

theorem main :
    ∃ H : Plane → ℝ, ContDiff ℝ ∞ H ∧ (∀ p, |H p| < Real.pi / 2) ∧
      ¬ ∃ F : ℝ → Plane → Plane, OneParameterSymplecticAction F ∧ Generates F H := by
  sorry

end OMA.S_mo_443004

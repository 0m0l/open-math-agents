import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Order.Filter.Finite

/-!
Source: https://mathoverflow.net/questions/374299
Credit: @Kay0k1

Unramified characters, for instance on GL(2) with degree the valuation
of the determinant. In the one dimensional model with unit vector 1 the
coefficient is z to the degree, for z on the unit circle. For arbitrary
filters of parameters, usual convergence is equivalent to uniform convergence
on compact sets of this coefficient, even after simultaneously multiplying
by every function of modulus at most one. This includes all unit-vector
coefficients of a fixed unitary representation twisted by these characters.
Degree one detects the parameter. This is a coefficient topology result,
not a classification of the Fell topology on higher dimensional irreducibles.
-/

namespace OMA.S_mo_374299

open Filter Topology

noncomputable def coeff {G : Type} (d : G → ℤ) (z : Circle) (g : G) : ℂ :=
  (z : ℂ) ^ d g

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] (d : G → ℤ),
      Continuous d → (∀ g h, d (g * h) = d g + d h) → (∃ u, d u = 1) →
      (∀ z g h, coeff d z (g * h) = coeff d z g * coeff d z h) ∧
      ∀ (I : Type) (l : Filter I) (a : I → Circle) (z : Circle),
        Tendsto (fun i => (a i : ℂ)) l (𝓝 (z : ℂ)) ↔
        ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ i in l, ∀ g ∈ K, ∀ c : ℂ, ‖c‖ ≤ 1 →
            dist (coeff d (a i) g * c) (coeff d z g * c) < ε := by
  sorry

end OMA.S_mo_374299

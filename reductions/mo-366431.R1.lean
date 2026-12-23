import OMAStatements.S_mo_366431

/-!
Credit: @bigdegenenergy

The linear-height case does not need the upper bound on family dimensions.
In positive dimension each height is nonconstant: otherwise every point is
critical, but a nonempty positive-dimensional manifold has more than two
points. Compactness gives a maximum and a minimum, so the two critical points
are precisely those two extrema, and the nonsingular Hessians are definite.

At a fixed point, if the differential of the realizing map loses rank, its
normal space has dimension at least two. Choose orthonormal vectors x and z
in that space. The point is critical for the heights in the whole semicircle
from x through z to -x. On a fixed nonzero tangent vector the corresponding
Hessian quadratic values vary continuously and have opposite signs at the two
ends. A zero in between contradicts definiteness. Hence there is a normal line
at each point, and exactly one of its two unit vectors has negative definite
Hessian there. This is the smooth maximizing Gauss map: a smooth local unit
normal to the immersion has the correct sign on a neighborhood if it has it
at the center, by openness of negative definiteness. The Gauss map is
bijective because each height has exactly one maximum, and its inverse is
smooth by the implicit function theorem on the chart differential of the
height, whose derivative in the manifold variable is the nonsingular Hessian.
The local solution is still a maximum because its Hessian stays negative
definite and every critical point is the unique maximum or unique minimum.
For dimension zero the carrier is discrete and the two-critical-point condition
itself gives exactly two points, hence a diffeomorphism to the zero-sphere.

The second proposition is only the remainder without a linear realization.
-/

namespace OMA.R_mo_366431_R1

open scoped ContDiff Manifold RealInnerProductSpace
open OMA.S_mo_366431 (E Sphere TwoPointMorse FamilyDimensions)

def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    (∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)) →
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞)

def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M],
    Nonempty (ContinuousMap.HomotopyEquiv M (Sphere n)) →
    IsGreatest (FamilyDimensions n M) n →
    (¬ ∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)) →
    Nonempty (Diffeomorph 𝓘(ℝ, E n) 𝓘(ℝ, E n) M (Sphere n) ∞)

theorem main : H1 → H2 → type_of% @OMA.S_mo_366431.main := by
  classical
  intro h1 h2 n M _ _ _ _ _ hHom hGreatest
  by_cases hLinear : ∃ F : M → E (n + 1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ F ∧
      ∀ x : Sphere n, TwoPointMorse n (fun y => ⟪(x : E (n + 1)), F y⟫)
  · exact h1 n M hLinear
  · exact h2 n M hHom hGreatest hLinear

end OMA.R_mo_366431_R1

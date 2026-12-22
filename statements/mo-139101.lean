import Mathlib

/-!
Source: https://mathoverflow.net/questions/139101

Which locally compact groups have norm-continuous unitary representations that separate
their points? The following is a scalar criterion, valid in particular for all locally
compact Hausdorff groups.

Write `δ_g` for the basis element of the complex group algebra corresponding to `g`.
For every `g ≠ 1` there must exist a positive semidefinite Hermitian sesquilinear form
`B` on the complex group algebra satisfying the following conditions:
* `B(δ_h x, δ_h y) = B(x,y)` for all `h, x, y`.
* For every `ε > 0`, eventually as `h → 1`, the inequality
  `B((δ_h - 1)x, (δ_h - 1)x).re ≤ ε² B(x,x).re` holds for all `x`.
* `B(δ_g - 1, δ_g - 1).re > 0`.

The second condition uses one neighborhood for all finitely supported `x`. The
form need not be positive definite. A unitary representation is expressed as a
monoid homomorphism from the group to bounded operators preserving vector norms.
Multiplicativity and the group inverse make the operators surjective isometries.
The Hilbert spaces can be taken in the universe of the group. The reverse
construction completes a seminorm on the complex group algebra of that group.
Separating points is equivalent to separating every nonidentity element from the
identity, by applying a group homomorphism to the quotient of two elements.

The source also asks in a comment whether there can be a gap between the class
in question and the SIN groups (groups with a conjugation-invariant neighborhood
basis at the identity). There is a locally compact Hausdorff group with separating
representations that fails this neighborhood condition. One example is the
restricted product of countably many copies of the symmetric group on three
points, relative to the subgroup fixing the first point in each copy.
-/

namespace OMA.S_mo_139101

open Filter
open scoped Topology

universe u

abbrev GroupAlgebra (G : Type u) := MonoidAlgebra ℂ G

noncomputable def delta {G : Type u} [Group G] (g : G) : GroupAlgebra G :=
  MonoidAlgebra.of ℂ G g

def HasSeparatingRepresentations (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : G →* (H →L[ℂ] H)),
      Continuous π ∧ (∀ h v, ‖π h v‖ = ‖v‖) ∧ π g ≠ 1

def ScalarCriterion (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ B : PreInnerProductSpace.Core ℂ (GroupAlgebra G),
      (∀ h : G, ∀ x y, B.inner (delta h * x) (delta h * y) = B.inner x y) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ x,
        (B.inner ((delta h - 1) * x) ((delta h - 1) * x)).re ≤
          ε ^ 2 * (B.inner x x).re) ∧
      0 < (B.inner (delta g - 1) (delta g - 1)).re

def HasSmallInvariantNeighborhoods (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Set G, U ∈ 𝓝 (1 : G) →
    ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧ V ⊆ U ∧
      ∀ h x : G, x ∈ V → h * x * h⁻¹ ∈ V

def HasSeparatingNonSINExample : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : T2Space G) (_ : LocallyCompactSpace G),
    HasSeparatingRepresentations G ∧ ¬ HasSmallInvariantNeighborhoods G

theorem main :
    (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G],
      HasSeparatingRepresentations G ↔ ScalarCriterion G) ∧ HasSeparatingNonSINExample := by
  sorry

end OMA.S_mo_139101

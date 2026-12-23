import Mathlib

/-!
The realization space of non-convex polyhedra

Source: https://mathoverflow.net/questions/469838

The question asks whether the general realization space remains connected after
removing degenerate realizations. This formalizes the connectedness question
for the tetrahedron, a 3-connected planar graph. A negative answer for this
graph disproves connectedness in general and also rules out contractibility.

The space consists of placements of its four labeled vertices in real
three-space, with the topology inherited from the product of vertex coordinate
spaces. Every face of the tetrahedron has three vertices, so the face
coplanarity condition holds for every placement. For four vertices, having
affine span of dimension three is equivalent to affine independence, which
also ensures distinct vertices. The space uses the placements themselves,
as in the question, with no quotient by motions, reflections, or relabelings.
-/

namespace OMA.S_mo_469838

/-- The nondegenerate realization space of the labeled tetrahedron. -/
def tetrahedronRealizations : Set (Fin 4 → Fin 3 → ℝ) :=
  {p | AffineIndependent ℝ p}

theorem main : IsConnected tetrahedronRealizations := by
  sorry

end OMA.S_mo_469838

import Mathlib

/-!
# Sphere identifications are structure, not a property

Source: https://mathoverflow.net/questions/483487
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks whether being a (pre)manifold, defined through a tangent sphere at each point, is a
property or extra structure. Scope: main is the classical point-set core of the answer, not a statement
inside cohesive type theory. For every n and every space T that is homeomorphic to the standard
n-sphere, the type of identifications of T with the n-sphere is never a subsingleton (two of them
differ by the antipodal map). So the tangent-sphere data is genuine structure, and one gets a
property only after truncating the identification to mere existence.
-/

namespace OMA.S_mo_483487

/-- The standard n-sphere, the unit sphere of Euclidean (n+1)-space. -/
abbrev StdSphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

theorem main :
    ∀ (n : ℕ) (T : Type) [TopologicalSpace T], Nonempty (T ≃ₜ StdSphere n) →
      ¬ Subsingleton (T ≃ₜ StdSphere n) := by
  sorry

end OMA.S_mo_483487

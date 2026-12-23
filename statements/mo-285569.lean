import Mathlib.Topology.Homeomorph.Defs

/-!
# Local vs global homogeneity of topological spaces

Source: https://mathoverflow.net/questions/285569

A topological space `X` is *rigid* if its homeomorphism group is trivial, i.e. the identity is the
only self-homeomorphism of `X`. The source asks whether there exists a (nontrivial) rigid
topological space `X` such that any two points `x, y ∈ X` have open neighborhoods `O_x, O_y` with
a homeomorphism `h : O_x ≃ₜ O_y` satisfying `h(x) = y`.

Conventions:
* `Nontrivial X` excludes the degenerate empty and one-point spaces.
* Neighborhoods `Ox`, `Oy` are open neighborhoods (`IsOpen Ox`, `IsOpen Oy`) with `x ∈ Ox` and
  `y ∈ Oy`, carrying the subspace topology.
-/

namespace OMA.S_mo_285569

/-- A topological space is rigid if its only self-homeomorphism is the identity. -/
def IsRigid (X : Type) [TopologicalSpace X] : Prop :=
  ∀ f : X ≃ₜ X, f = Homeomorph.refl X

/-- Every pair of points admits open neighborhoods linked by a basepoint-preserving homeomorphism. -/
def LocallyHomogeneous (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x y : X, ∃ (Ox Oy : Set X) (hx : x ∈ Ox) (hy : y ∈ Oy),
    IsOpen Ox ∧ IsOpen Oy ∧ ∃ h : Ox ≃ₜ Oy, h ⟨x, hx⟩ = ⟨y, hy⟩

/-- Does there exist a nontrivial rigid topological space that is locally homogeneous? -/
theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ IsRigid X ∧ LocallyHomogeneous X := by
  sorry

end OMA.S_mo_285569

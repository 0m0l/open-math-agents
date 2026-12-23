import Mathlib

/-!
MathOverflow 331890, question 1. The reduction is the quotient of the
specified complex moment level by a subgroup of the coordinate phase torus.
The radius-squared coordinates absorb the common factor π. The condition
on the kernel is the condition on the recession cone of the affine slice.
https://mathoverflow.net/questions/331890/inferring-properties-of-toric-manifolds-through-delzants-description
-/

namespace OMA.S_mo_331890

open Set
open scoped Topology

variable {ι E Q : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q]

noncomputable def radii (z : ι → ℂ) : ι → ℝ := fun i => ‖z i‖ ^ 2

abbrev Level (A : (ι → ℝ) →L[ℝ] E) (p : E) :=
  {z : ι → ℂ // A (radii z) = p}

theorem main : ∀ (A : (ι → ℝ) →L[ℝ] E) (p : E)
    (K : Subgroup (ι → ℂˣ))
    (hK : ∀ k : K, ∀ i, ‖(((k : ι → ℂˣ) i : ℂˣ) : ℂ)‖ = 1)
    (q : Level A p → Q) (hq : Topology.IsQuotientMap q)
    (horbit : ∀ x y : Level A p, q x = q y ↔
      ∃ k : K, ∀ i, (y : ι → ℂ) i = (((k : ι → ℂˣ) i : ℂˣ) : ℂ) * (x : ι → ℂ) i)
    (hlevel : Nonempty (Level A p)),
    CompactSpace Q ↔ (∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → A u = 0 → u = 0) := by
  sorry

end OMA.S_mo_331890

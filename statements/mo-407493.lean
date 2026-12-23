import Mathlib

/-!
# 4D point groups forcing an isotropic moment of inertia

Source: https://mathoverflow.net/questions/407493

A 4D point group `G ≤ O(4)` forces every `G`-invariant rigid body (equivalently, every
`G`-invariant positive semidefinite second-moment tensor `J`, since the 4D inertia operator
`ω ↦ J ω + ω J` on `⋀² ℝ⁴` is a scalar multiple of the identity iff `J` is a scalar multiple
of the identity) to have an isotropic moment of inertia if and only if the standard action
of `G` on `ℝ⁴` is irreducible (has no proper nonzero `G`-invariant linear subspace).
-/

namespace OMA.S_mo_407493

/-- A subgroup `G ≤ O(4)` forces every `G`-invariant positive semidefinite symmetric
`4 × 4` second-moment tensor to be isotropic (a scalar multiple of the identity). -/
def ForcesIsotropicInertia (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ)) : Prop :=
  ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.PosSemidef →
    (∀ g ∈ G, g.1 * J * g.1.transpose = J) →
    ∃ c : ℝ, J = c • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- The standard linear action of `G ≤ O(4)` on `ℝ⁴` is irreducible. -/
def IsIrreducibleAction (G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ)) : Prop :=
  ∀ W : Submodule ℝ (Fin 4 → ℝ),
    (∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- A 4D point group `G ≤ O(4)` forces an isotropic moment of inertia if and only if its
standard action on `ℝ⁴` is irreducible. -/
theorem main :
    ∀ G : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ),
      ForcesIsotropicInertia G ↔ IsIrreducibleAction G := by
  sorry

end OMA.S_mo_407493

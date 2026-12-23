import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Matrix

/-!
# MathOverflow 500215 — Continuous transitive action on the unit tangent bundle of `S²`

As noted in the top comment on MathOverflow 500215, working with smooth diffeomorphisms (already
with the compact connected Lie subgroup `SO(3) ≤ Diff₀(S²)`), there is a continuous transitive
action on the compact 3-manifold `T¹ S²` (the fiberwise `ℝ_{>0}`-projectivization of the tangent
bundle of `S²`, realized as orthonormal pairs `(p, v) ∈ S² × S²` with `⟨p, v⟩ = 0`).

In fact, `SO(3)` acts continuously and simply transitively on `T¹ S²` via `A • (p, v) = (A p, A v)`,
yielding an explicit homeomorphism `SO(3) ≃ₜ T¹ S²`, and `T¹ S²` is compact.
-/

namespace OMA.S_mo_500215

open Matrix

/-- The unit tangent bundle `T¹ S²` of the 2-sphere, realized as orthonormal pairs
`(p, v) ∈ ℝ³ × ℝ³` with `‖p‖² = 1`, `‖v‖² = 1`, and `⟨p, v⟩ = 0`. -/
abbrev UnitTangentS2 : Type :=
  { x : (Fin 3 → ℝ) × (Fin 3 → ℝ) //
    (∑ i : Fin 3, x.1 i ^ 2 = 1) ∧
    (∑ i : Fin 3, x.2 i ^ 2 = 1) ∧
    (∑ i : Fin 3, x.1 i * x.2 i = 0) }

/-- `T¹ S²` is compact, and `SO(3)` acts continuously and simply transitively on `T¹ S²` via
`(A, (p, v)) ↦ (A *ᵥ p, A *ᵥ v)`, inducing a homeomorphism `SO(3) ≃ₜ T¹ S²`. -/
theorem main :
    CompactSpace UnitTangentS2 ∧
    ∃ (act : Matrix.specialOrthogonalGroup (Fin 3) ℝ → UnitTangentS2 → UnitTangentS2),
      (∀ A x, (act A x).1 = (A.1 *ᵥ x.1.1, A.1 *ᵥ x.1.2)) ∧
      Continuous (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × UnitTangentS2 => act p.1 p.2) ∧
      (∀ x y : UnitTangentS2, ∃! A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, act A x = y) ∧
      Nonempty (Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃ₜ UnitTangentS2) := by
  sorry

end OMA.S_mo_500215

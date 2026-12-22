import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Defs

/-!
# Codimension-two embeddings of high-dimensional closed hyperbolic manifolds

Source: https://mathoverflow.net/questions/108714
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The hyperboloid model is parametrized by spatial coordinates. Its hyperbolic
distance has hyperbolic cosine given by the Lorentz pairing below. A closed
hyperbolic manifold is represented as the quotient by a free, properly
discontinuous group of hyperbolic isometries. The embedding is expressed by its
lift, a smooth immersion whose fibers are the orbits. A compact set meeting every orbit expresses
cocompactness of the action.
-/

namespace OMA.S_mo_108714

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The hyperbolic cosine of distance in the hyperboloid coordinates. -/
noncomputable def coshDistance {n : ℕ} (x y : Euclidean n) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ x y

/-- A free, properly discontinuous action by hyperbolic isometries. -/
def IsHyperbolicAction {n : ℕ} (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)) : Prop :=
  (∀ g : Γ, ∀ x y, coshDistance (g.val x) (g.val y) = coshDistance x y) ∧
  (∀ x : Euclidean n, ∃ U : Set (Euclidean n), IsOpen U ∧ x ∈ U ∧
    ∀ g : Γ, g ≠ 1 → Disjoint U (g.val '' U))

/-- Some closed hyperbolic n-manifold, with n > 10000, embeds smoothly in ℝ^(n+2). -/
theorem main : ∃ (n : ℕ) (Γ : Subgroup (Euclidean n ≃ₜ Euclidean n))
    (f : Euclidean n → Euclidean (n + 2)),
    10000 < n ∧ IsHyperbolicAction Γ ∧ ContDiff ℝ ⊤ f ∧
      (∀ x, Function.Injective (fderiv ℝ f x)) ∧
      (∀ x y, f x = f y ↔ ∃ g : Γ, g.val x = y) ∧
      ∃ K : Set (Euclidean n), IsCompact K ∧
        ∀ x : Euclidean n, ∃ y ∈ K, ∃ g : Γ, g.val y = x := by
  sorry

end OMA.S_mo_108714

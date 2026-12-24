import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic

/-!
# Exotic smooth structures on open hyperbolic manifolds

user17150, MathOverflow 227786
https://mathoverflow.net/questions/227786

The question asks for an example in some dimension. The complete hyperbolic
metric belongs to the first manifold. The second manifold has the same
topology and a different smoothing. There is no volume hypothesis.

The MathOverflow discussion points to exotic ℝ⁴ and to the noncompact
finite-volume examples in Farrell and Jones, Theorem 0.1.
https://doi.org/10.4310/jdg/1214454295

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_227786

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure SmoothManifold (n : ℕ) where
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [hausdorff : T2Space Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  [charted : ChartedSpace (E n) Carrier]
  [smooth : IsManifold (𝓘(ℝ, E n)) ∞ Carrier]

instance {n : ℕ} (M : SmoothManifold n) : TopologicalSpace M.Carrier := M.topology
instance {n : ℕ} (M : SmoothManifold n) : T2Space M.Carrier := M.hausdorff
instance {n : ℕ} (M : SmoothManifold n) : SecondCountableTopology M.Carrier :=
  M.secondCountable
instance {n : ℕ} (M : SmoothManifold n) : ChartedSpace (E n) M.Carrier := M.charted
instance {n : ℕ} (M : SmoothManifold n) : IsManifold (𝓘(ℝ, E n)) ∞ M.Carrier := M.smooth

/-- The hyperbolic cosine of the distance in spatial coordinates on the upper sheet. -/
noncomputable def coshDist {n : ℕ} (x y : E n) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ x y

/-- A complete real hyperbolic structure, presented as a smooth quotient of
hyperbolic space. The isometric deck transformations act transitively on
each fiber of the cover. -/
def HasCompleteHyperbolicMetric {n : ℕ} (M : SmoothManifold n) : Prop :=
  ∃ p : E n → M.Carrier, Function.Surjective p ∧ IsCoveringMap p ∧
    IsLocalDiffeomorph (𝓘(ℝ, E n)) (𝓘(ℝ, E n)) ∞ p ∧
    ∀ x y : E n, p x = p y →
      ∃ g : E n ≃ E n, g x = y ∧ (∀ z, p (g z) = p z) ∧
        ∀ z w, coshDist (g z) (g w) = coshDist z w

theorem main : ∃ (n : ℕ) (_ : 2 ≤ n) (M N : SmoothManifold n),
    ¬ IsCompact (Set.univ : Set M.Carrier) ∧ HasCompleteHyperbolicMetric M ∧
      Nonempty (M.Carrier ≃ₜ N.Carrier) ∧
      ¬ Nonempty (M.Carrier ≃ₘ⟮𝓘(ℝ, E n), 𝓘(ℝ, E n)⟯ N.Carrier) := by
  sorry

end OMA.S_mo_227786

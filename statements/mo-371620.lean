import Mathlib

namespace OMA.S_mo_371620

open Filter Topology
open scoped Manifold ContDiff

abbrev Plane (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Model (k : ℕ) := Plane k × ℝ

-- Each leaf has its own global Euclidean coordinates, even when it is dense.
def PlaneFoliation (k : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Model k) M]
    (leaf : M → Plane k → M) : Prop :=
  (∀ x, Function.Injective (leaf x)) ∧
  (∀ x, x ∈ Set.range (leaf x)) ∧
  (∀ x y, y ∈ Set.range (leaf x) → Set.range (leaf y) = Set.range (leaf x)) ∧
  -- In a common chart near p, all leaf parametrizations locally describe open plaques.
  ∀ p : M, ∃ φ : M → Model k,
    IsLocalDiffeomorphAt 𝓘(ℝ, Model k) 𝓘(ℝ, Model k) ∞ φ p ∧
    ∀ᶠ q in 𝓝 p, ∀ (x : M) (u : Plane k), leaf x u = q →
      IsLocalDiffeomorphAt 𝓘(ℝ, Plane k) 𝓘(ℝ, Plane k) ∞
        (fun v => (φ (leaf x v)).1) u ∧
      ∀ᶠ v in 𝓝 u, (φ (leaf x v)).2 = (φ q).2

theorem main : ∀ (k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model k) M]
    [IsManifold 𝓘(ℝ, Model k) ∞ M] (leaf : M → Plane k → M),
    PlaneFoliation k leaf →
    ∃ a : Plane k → M → M,
      (∀ x, a 0 x = x) ∧
      (∀ u v x, a (u + v) x = a u (a v x)) ∧
      ContMDiff (𝓘(ℝ, Plane k).prod 𝓘(ℝ, Model k)) 𝓘(ℝ, Model k) ∞
        (Function.uncurry a) ∧
      (∀ x, IsDiscrete {u | a u x = x}) ∧
      ∀ x, Set.range (fun u => a u x) = Set.range (leaf x) := by sorry

end OMA.S_mo_371620

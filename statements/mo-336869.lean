import Mathlib

namespace OMA.S_mo_336869

open Filter Topology

abbrev Sphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]

-- Every sequence of distinct elements has a subsequence collapsing
-- locally uniformly away from one exceptional point.
def ConvergenceAction : Prop :=
  ContinuousConstSMul G X ∧
  ∀ g : ℕ → G, Function.Injective g →
    ∃ (φ : ℕ → ℕ) (a b : X), StrictMono φ ∧
      ∀ K : Set X, IsCompact K → a ∉ K →
        ∀ U ∈ 𝓝 b, ∀ᶠ i in atTop, ∀ x ∈ K, g (φ i) • x ∈ U

variable {X}

def Conical (x : X) : Prop :=
  ∃ (g : ℕ → G) (a b : X), Function.Injective g ∧ a ≠ b ∧
    Tendsto (fun i => g i • x) atTop (𝓝 a) ∧
    ∀ y : X, y ≠ x → Tendsto (fun i => g i • y) atTop (𝓝 b)

-- The infinite stabilizer acts properly and cocompactly off its fixed point.
def BoundedParabolic (x : X) : Prop :=
  Infinite (MulAction.stabilizer G x) ∧
  (∀ K : Set X, IsCompact K → x ∉ K →
    {g : G | g • x = x ∧ ∃ y ∈ K, g • y ∈ K}.Finite) ∧
  ∃ K : Set X, IsCompact K ∧ x ∉ K ∧
    ∀ y : X, y ≠ x → ∃ g : G, g • x = x ∧ g • y ∈ K

-- Geometric finiteness on the sphere realizes it as the Bowditch boundary.
theorem main :
    ∃ (n : ℕ) (G : Type) (_ : Group G) (_ : MulAction G (Sphere n)),
      0 < n ∧ Group.FG G ∧ ConvergenceAction G (Sphere n) ∧
      (∀ x : Sphere n, Conical G x ∨ BoundedParabolic G x) ∧
      (∃ x : Sphere n, BoundedParabolic G x) ∧
      ∀ x : Sphere n, BoundedParabolic G x →
        Group.IsNilpotent (MulAction.stabilizer G x) ∧
        3 ≤ Group.nilpotencyClass (MulAction.stabilizer G x) := by sorry

end OMA.S_mo_336869

import Mathlib
open Set Filter Function Topology Manifold Laplacian
open scoped ContDiff

namespace OMA.S_mo_356074

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Includes the Laplace-Beltrami operator of every smooth metric. -/
structure LocalOp (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (L : (M → ℝ) → M → ℝ) : Prop where
  smooth : ∀ u, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ u → ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ (L u)
  add : ∀ u v, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ u → ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ v → L (u + v) = L u + L v
  smul : ∀ (a : ℝ) u, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ u → L (a • u) = a • L u
  germ : ∀ u v x, u =ᶠ[𝓝 x] v → L u x = L v x

def AdmissibleData (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (L : (M → ℝ) → M → ℝ) (f u B : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ u ∧ ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ B ∧ ∀ x, u x < 0 ∧ 0 < B x ∧ -f x * u x + B x = L u x

/-- A singleton suffices literally. For the open region intended in the edit,
no condition on f admitting a solution can force constancy when B may vary. -/
def NoForcing (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (L : (M → ℝ) → M → ℝ) : Prop :=
  ∀ f u B : M → ℝ, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ f → (∃ x, f x = 0) →
    AdmissibleData n L f u B →
    (∃ s : Set M, s.Nonempty ∧ ∃ c : ℝ, ∀ x ∈ s, u x = c) ∧
    ∃ v C : M → ℝ, AdmissibleData n L f v C ∧
      ∀ U : Set M, IsOpen U → U.Nonempty → ∀ c : ℝ, ¬ ∀ x ∈ U, v x = c

theorem main :
    (∀ n : ℕ, 0 < n → NoForcing n (Rn n) (fun u => Δ u)) ∧
    (∀ (n : ℕ), 0 < n → ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
      [IsManifold 𝓘(ℝ, Rn n) ∞ M] [T2Space M] [CompactSpace M]
      (L : (M → ℝ) → M → ℝ), LocalOp n M L → NoForcing n M L) := by sorry

end OMA.S_mo_356074

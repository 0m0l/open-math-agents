import Mathlib
/-! # Fundamental vector field
https://mathoverflow.net/questions/414986 -/
namespace OMA.S_mo_414986
open scoped Manifold ContDiff
variable {E F V A B C G M Z : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable (I : ModelWithCorners ℝ E A) (J : ModelWithCorners ℝ F B) (K : ModelWithCorners ℝ V C)
variable [Group G] [TopologicalSpace G] [ChartedSpace A G] [LieGroup I ∞ G]
variable [TopologicalSpace M] [ChartedSpace B M] [IsManifold J ∞ M]
variable [TopologicalSpace Z] [ChartedSpace C Z] [IsManifold K ∞ Z] [MulAction G Z]
/-- `q` presents the associated quotient by its fibers. `c` is the one-parameter subgroup for `-X`, specified by its multiplication law and initial velocity. -/
theorem main : ∀ (H : Subgroup G) [MulAction H M] (q : G × M → Z),
    Function.Surjective q → (∀ g g' : G, ∀ m m' : M, q (g,m) = q (g',m') ↔ ∃ h : H, g' = g * h ∧ m' = h⁻¹ • m) →
    (∀ a g : G, ∀ m : M, a • q (g,m) = q (a*g,m)) → ContMDiff (I.prod J) K ∞ q →
    ∀ (X : TangentSpace I (1:G)) (c : ℝ → G), c 0 = 1 → (∀ s t, c (s+t) = c s * c t) → ContMDiff 𝓘(ℝ,ℝ) I ∞ c →
    mfderiv 𝓘(ℝ,ℝ) I c 0 1 = -X → ∀ (g : G) (m : M),
    mfderiv 𝓘(ℝ,ℝ) K (fun t => c t • q (g,m)) 0 1 =
    mfderiv (I.prod J) K q (g,m) (mfderiv I (I.prod J) (fun a : G => (a*g,m)) 1 (-X)) := by sorry
end OMA.S_mo_414986

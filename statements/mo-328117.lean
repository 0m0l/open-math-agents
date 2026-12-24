import Mathlib

/-!
# Circle foliations not induced by circle actions on a compact orientable manifold

Source: https://mathoverflow.net/questions/328117/circle-foliations-not-induced-by-circle-actions-on-an-compact-orientable-manif
Author: D. Corro (CC BY-SA 4.0)

Question: Does there exist a compact, connected, oriented smooth manifold `E` carrying a regular
foliation by circles (a partition into embedded smooth submanifolds diffeomorphic to `S¹` whose
tangent spaces are spanned by a smooth nowhere-vanishing vector field `X`) that does not come from
a smooth circle action (i.e., a smooth `ℝ/ℤ`-action whose orbits are precisely the leaves)?

Conventions:
* `E` is modeled as a compact, connected, Hausdorff, second-countable smooth `n`-manifold
  (`ChartedSpace (EuclideanSpace ℝ (Fin n)) E`, `IsManifold (𝓡 n) ∞ E`) with `1 ≤ n`.
* Orientability is expressed by an open cover of charts in the maximal atlas whose transition maps
  have strictly positive Jacobian determinant at every overlap point.
* The foliation is specified by a smooth nowhere-vanishing vector field `X` all of whose maximal
  integral curves are periodic (smooth `T`-periodic curves `γ : ℝ → E` with `γ' = X ∘ γ` and
  `InjOn γ [0, T)`). Since `X` is smooth and nowhere vanishing on a compact manifold, the flow-box
  theorem ensures these orbits form a regular smooth 1-dimensional foliation by embedded circles.
* "Induced by a circle action" means there exists a smooth 1-periodic flow `act : ℝ → E → E`
  (descending to a smooth `ℝ/ℤ ≅ S¹`-action, allowing finite stabilizers) whose orbits coincide
  with the leaves of `X`.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_328117

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

/-- Euclidean `n`-space. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `M` admits an oriented smooth atlas: a covering family of smooth charts compatible with the
smooth structure of `M` whose pairwise transition maps have strictly positive Jacobian determinant
at every overlap point. -/
def OrientedAtlas (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] : Prop :=
  ∃ (A : Set (OpenPartialHomeomorph M (Euc n))),
    (∀ e ∈ A, e ∈ StructureGroupoid.maximalAtlas M (contDiffGroupoid ∞ (𝓡 n))) ∧
    (⋃ e ∈ A, e.source) = Set.univ ∧
    ∀ e₁ ∈ A, ∀ e₂ ∈ A, ∀ p ∈ e₁.source ∩ e₂.source,
      0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap

/-- `y` lies on a smooth global integral curve of `X` passing through `x`. -/
def SameLeaf (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (X : ∀ x : M, TangentSpace (𝓡 n) x) (x y : M) : Prop :=
  ∃ (γ : ℝ → M),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ ∧
    γ 0 = x ∧
    (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ) = X (γ t)) ∧
    ∃ t : ℝ, γ t = y

/-- A smooth nowhere-vanishing vector field whose maximal integral curves are all embedded circles,
giving a regular smooth foliation of `M` by circles. -/
def IsCircleFoliation (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (X : ∀ x : M, TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) ∧
  (∀ x : M, X x ≠ 0) ∧
  ∀ x : M, ∃ (γ : ℝ → M) (T : ℝ),
    0 < T ∧
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ ∧
    γ 0 = x ∧
    (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ) = X (γ t)) ∧
    (∀ t : ℝ, γ (t + T) = γ t) ∧
    Set.InjOn γ (Set.Ico 0 T)

/-- The circle foliation tangent to `X` is induced by a smooth circle (`ℝ/ℤ`) action whose orbits
are precisely the leaves of `X`. -/
def InducedByCircleAction (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (X : ∀ x : M, TangentSpace (𝓡 n) x) : Prop :=
  ∃ act : ℝ → M → M,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun p : ℝ × M => act p.1 p.2) ∧
    (∀ x : M, act 0 x = x) ∧
    (∀ s t : ℝ, ∀ x : M, act (s + t) x = act s (act t x)) ∧
    (∀ x : M, act 1 x = x) ∧
    (∀ x y : M, (∃ t : ℝ, act t x = y) ↔ SameLeaf n M X x y)

theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (Euc n) M) (_ : IsManifold (𝓡 n) ∞ M)
      (X : ∀ x : M, TangentSpace (𝓡 n) x),
      1 ≤ n ∧
      OrientedAtlas n M ∧
      IsCircleFoliation n M X ∧
      ¬ InducedByCircleAction n M X := by
  sorry

end OMA.S_mo_328117

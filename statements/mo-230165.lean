import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Glueing together functions defined on the leaves of a foliation

Source: https://mathoverflow.net/questions/230165

Let M be a smooth manifold partitioned into the leaves (M_a)_{a ∈ A} of a regular foliation,
covered by simple foliated charts (U_i)_{i ∈ I} where each U_i is homeomorphic to a product
T_i × V_i whose plaques {x} × V_i lie in single leaves. Given a family of functions
f_a : M_a → ℝ on the leaves, there exists a (unique) smooth simultaneous extension
F : M → ℝ with F|_{M_a} = f_a for all a if and only if for every foliated chart U_i
there is a local smooth extension F_i on U_i agreeing with each f_a on U_i ∩ M_a.
-/

open scoped ContDiff Manifold Topology

namespace OMA.S_mo_230165

/-- A regular foliation atlas on a topological space M whose leaves partition M:
an open cover (U_i)_{i ∈ I} together with product charts φ_i : U_i ≃ T_i × V_i
whose plaques (fibers of the first projection) lie inside single leaves. -/
structure RegularFoliation {M : Type} [TopologicalSpace M] (A : Type) where
  leaf : A → Set M
  isPartition : ∀ p : M, ∃! a : A, p ∈ leaf a
  I : Type
  U : I → Set M
  isOpen_U : ∀ i : I, IsOpen (U i)
  cover_U : ⋃ i : I, U i = Set.univ
  T : I → Type
  V : I → Type
  [topT : ∀ i : I, TopologicalSpace (T i)]
  [topV : ∀ i : I, TopologicalSpace (V i)]
  chart : ∀ i : I, OpenPartialHomeomorph M (T i × V i)
  source_eq : ∀ i : I, (chart i).source = U i
  plaque_in_leaf : ∀ (i : I) (p q : M), p ∈ U i → q ∈ U i →
    (chart i p).1 = (chart i q).1 → ∀ a : A, p ∈ leaf a → q ∈ leaf a

/-- For a regular foliation on a smooth manifold M and functions f_a defined on each leaf M_a,
a smooth simultaneous extension F : M → ℝ exists (and is unique) if and only if
the leafwise functions admit a smooth extension on every simple foliated chart U_i. -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      {A : Type} (ℱ : RegularFoliation (M := M) A)
      (f : ∀ a : A, ℱ.leaf a → ℝ),
      (∃! F : M → ℝ,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F ∧
        ∀ (a : A) (x : ℱ.leaf a), F x = f a x) ↔
      (∀ i : ℱ.I, ∃ F_i : M → ℝ,
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F_i (ℱ.U i) ∧
        ∀ (a : A) (x : ℱ.leaf a), (x : M) ∈ ℱ.U i → F_i x = f a x) := by
  sorry

end OMA.S_mo_230165

import Mathlib

/-!
# Are there "non-$C^1$ differentiable manifolds" that don't admit a $C^1$-structure?

Source: https://mathoverflow.net/questions/492925
Credit: @aysms

Question (as posed): every `C^1` manifold admits a smooth structure. Relax the definition of a
smooth manifold so that the transition maps need only be differentiable. Does every such
"non-`C^1` differentiable manifold" admit a compatible `C^1` atlas?

Conventions.
* A manifold is a Hausdorff, second countable space `M` with an atlas of charts to `ℝⁿ`
  (`EuclideanSpace ℝ (Fin n)`, no boundary). An atlas is a set of partial homeomorphisms
  `M → ℝⁿ` whose sources cover `M`.
* A differentiable atlas: every transition map `e⁻¹ ≫ f` between charts of the atlas is
  (Fréchet) differentiable at every point of its domain, with no continuity required of the
  derivative. Since the condition is imposed for every ordered pair of charts, the inverse of each
  transition map is differentiable too.
* A `C^1` atlas: every transition map is `C^1` on its domain.
* Compatible: the union of the two atlases is still a differentiable atlas, i.e. the transition
  maps between a chart of the given atlas and a chart of the new one are differentiable, in both
  directions.
* The statement records the affirmative answer, as the question is posed.
-/

namespace OMA.S_mo_492925

/-- The transition maps from charts of `A` to charts of `B` are differentiable on their domains. -/
def DifferentiableTransitions {M : Type} [TopologicalSpace M] {n : ℕ}
    (A B : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ e ∈ A, ∀ f ∈ B, DifferentiableOn ℝ (e.symm.trans f) (e.symm.trans f).source

/-- The sources of the charts of `A` cover `M`. -/
def Covers {M : Type} [TopologicalSpace M] {n : ℕ}
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))) : Prop :=
  (⋃ e ∈ A, e.source) = Set.univ

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))),
      Covers A → DifferentiableTransitions A A →
        ∃ B : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
          Covers B ∧
          (∀ e ∈ B, ∀ f ∈ B, ContDiffOn ℝ 1 (e.symm.trans f) (e.symm.trans f).source) ∧
          DifferentiableTransitions A B ∧ DifferentiableTransitions B A := by
  sorry

end OMA.S_mo_492925

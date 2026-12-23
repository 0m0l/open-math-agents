import Mathlib

/-!
# Homotopical generalizations of the isotopy extension theorem

Source: https://mathoverflow.net/questions/430382
Credit: @bufoproover

Suppose `f : M₁ → M₂` is a homotopy equivalence of topological spaces and
its mapping cylinder is given a topological embedding into `ℝ^d`. The
mapping cylinder is the quotient of the disjoint union of `M₁ × [0, 1]`
and `M₂` by the identifications of `(x, 1)` with `f x` in the `M₂`
summand. It carries the quotient topology. Its two ends are the images
of `M₁ × {0}` and the `M₂` summand.

Take `d` to be a nonnegative integer, with the coordinates of `ℝ^d`
indexed by `Fin d`, and model `S^d` by the one-point compactification of
`ℝ^d`. For the given cylinder embedding, let `i₁` and `i₂` be the maps
of the two ends into `S^d` obtained using the canonical inclusion of
`ℝ^d`. The complements are taken in `S^d` of the ranges of `i₁` and `i₂`
and carry their subspace topologies.

Is there a homotopy equivalence `F : S^d → S^d` with
`F (i₁ x) = i₂ (f x)` for every `x : M₁`, such that the restriction of
that same `F` maps the first complement into the second and is a
homotopy equivalence between them? The source also offers to assume
that `d` is arbitrarily high; the statement below gives the affirmative
answer to the original question without a lower bound on `d`.
-/

namespace OMA.S_mo_430382

def cylinderRel {X Y : Type*} (f : X → Y) (a b : (X × ↥unitInterval) ⊕ Y) :
    Prop :=
  ∃ x : X, a = Sum.inl (x, 1) ∧ b = Sum.inr (f x)

abbrev MappingCylinder {X Y : Type*} (f : X → Y) := Quot (cylinderRel f)

abbrev AmbientSphere (d : ℕ) := OnePoint (EuclideanSpace ℝ (Fin d))

theorem main :
    ∀ (d : ℕ) (M₁ : Type*) (M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
      (f : ContinuousMap.HomotopyEquiv M₁ M₂)
      (e : MappingCylinder (⇑f) → EuclideanSpace ℝ (Fin d)),
      Topology.IsEmbedding e →
      let i₁ : M₁ → AmbientSphere d :=
        fun x => OnePoint.some (e (Quot.mk (cylinderRel (⇑f)) (Sum.inl (x, 0))))
      let i₂ : M₂ → AmbientSphere d :=
        fun y => OnePoint.some (e (Quot.mk (cylinderRel (⇑f)) (Sum.inr y)))
      let C₁ : Set (AmbientSphere d) := (Set.range i₁)ᶜ
      let C₂ : Set (AmbientSphere d) := (Set.range i₂)ᶜ
      ∃ F : ContinuousMap.HomotopyEquiv (AmbientSphere d) (AmbientSphere d),
        (∀ x : M₁, F (i₁ x) = i₂ (f x)) ∧
        ∃ G : ContinuousMap.HomotopyEquiv ↥C₁ ↥C₂,
          ∀ x : ↥C₁, (G x).val = F x.val := by
  sorry

end OMA.S_mo_430382

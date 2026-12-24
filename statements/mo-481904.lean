import Mathlib

/-! # Extending triangulations on surfaces
Source: MathOverflow question 481904
The claim concerns every connected Hausdorff second-countable topological surface,
possibly with boundary and either compact or noncompact.
Every topological embedding of the realization of a finite simplicial complex into
such a surface extends to a homeomorphism from a larger simplicial complex onto it.
Realizations use barycentric coordinates and the weak topology from the simplices.
The larger complex retains every original face, and the inclusion gives new vertices
zero barycentric coordinates on the original realization. -/

namespace OMA.S_mo_481904

open Set TopologicalSpace

universe u v

noncomputable def faceSimplex {V : Type v} (s : Finset V) : Set (V → ℝ) := by
  classical
  exact convexHull ℝ ((fun a : V => Pi.single a (1 : ℝ)) '' (s : Set V))

noncomputable def realization {V : Type v} (K : PreAbstractSimplicialComplex V) :
    Set (V → ℝ) :=
  ⋃ s : ↥(K.faces), faceSimplex s.val

noncomputable def realizationTopology {V : Type v} (K : PreAbstractSimplicialComplex V) :
    TopologicalSpace ↥(realization K) :=
  ⨆ s : ↥(K.faces),
    TopologicalSpace.coinduced
      (Set.inclusion (show faceSimplex s.val ⊆ realization K from
        Set.subset_iUnion (fun t : ↥(K.faces) => faceSimplex t.val) s))
      inferInstance

theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
      (V : Type v) (K : PreAbstractSimplicialComplex V),
      K.faces.Finite →
      ∀ (f : ↥(realization K) → M),
        @Topology.IsEmbedding ↥(realization K) M (realizationTopology K)
          ‹TopologicalSpace M› f →
        ∃ (W : Type v) (K' : PreAbstractSimplicialComplex (V ⊕ W)),
          (∀ s ∈ K.faces, s.map Function.Embedding.inl ∈ K'.faces) ∧
          ∃ f' : @Homeomorph ↥(realization K') M (realizationTopology K')
              ‹TopologicalSpace M›,
            ∀ x : ↥(realization K), ∃ y : ↥(realization K'),
              y.val = Sum.elim x.val (fun _ => 0) ∧ f' y = f x := by
  sorry

end OMA.S_mo_481904
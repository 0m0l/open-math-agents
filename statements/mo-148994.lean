import Mathlib.Topology.Compactness.Compact

/-!
Source: https://mathoverflow.net/questions/148994
Credit: @Kay0k1

Topological reconstruction for the quasi-net part of an affinoid atlas.
Assume the chart images K are closed compact subsets (as for compact
affinoid domains in a Hausdorff space). The quasi-net requirement says
that every point has a neighbourhood made of finitely many charts all
containing it. It is equivalent to existence of compact neighbourhoods
and cofinality of finite chart unions among compact subsets. Furthermore
the closed sets, hence the topology, are then detected on the charts.

This isolates the extra finiteness condition on an atlas of points; it
does not construct analytic structure, treat nonclosed charts or prove
representability of arbitrary sheaves. The criterion may also be applied
to the induced atlas on overlaps to test the further net condition.
-/

namespace OMA.S_mo_148994

open Set Topology

def QuasiNet {X I : Type} [TopologicalSpace X] (K : I → Set X) : Prop :=
  ∀ x : X, ∃ s : Set I, s.Finite ∧ (∀ i ∈ s, x ∈ K i) ∧ (⋃ i ∈ s, K i) ∈ 𝓝 x

theorem main :
    ∀ (X I : Type) [TopologicalSpace X] (K : I → Set X),
      (∀ i, IsClosed (K i)) → (∀ i, IsCompact (K i)) →
      (QuasiNet K ↔
        (∀ x : X, ∃ C ∈ 𝓝 x, IsCompact C) ∧
        (∀ C : Set X, IsCompact C → ∃ s : Set I, s.Finite ∧ C ⊆ ⋃ i ∈ s, K i)) ∧
      (QuasiNet K → ∀ F : Set X, IsClosed F ↔ ∀ i, IsClosed (F ∩ K i)) := by
  sorry

end OMA.S_mo_148994

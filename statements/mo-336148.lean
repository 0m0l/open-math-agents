import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-!
Source: https://mathoverflow.net/questions/336148
Credit: @Kay0k1

A structural result for the order of Hausdorff compactifications, rather
than a survey. Given two dense embeddings into compact Hausdorff spaces,
form the joint closure of their diagonal copy. Domination is equivalent
to that closed correspondence being single-valued on the first side.
No totality, continuity or surjectivity test is needed. The factor map
is unique. This applies in particular to locally compact Hausdorff spaces;
local compactness is unnecessary for this comparison test.
-/

namespace OMA.S_mo_336148

open Set Topology

def joint {X K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    (i : X → K) (j : X → L) : Set (K × L) :=
  closure (range fun x => (i x, j x))

theorem main :
    ∀ (X K L : Type) [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace L]
      [CompactSpace K] [CompactSpace L] [T2Space K] [T2Space L]
      (i : X → K) (j : X → L), IsEmbedding i → IsEmbedding j →
      DenseRange i → DenseRange j →
      ((∃! f : K → L, Continuous f ∧ Function.Surjective f ∧ ∀ x, f (i x) = j x) ↔
        ∀ k a b, (k,a) ∈ joint i j → (k,b) ∈ joint i j → a = b) := by
  sorry

end OMA.S_mo_336148

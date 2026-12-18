import Mathlib

/-!
https://mathoverflow.net/questions/288787

Does a completely regular ccc space with a G-delta diagonal consistently
fail to be productively ccc? We construct one in the presence of a Suslin
order of size at most the continuum. This is the usual consistent Suslin
line hypothesis in its positive existence form: one may take a dense
Suslin order of size aleph-one, without requiring Dedekind completion.
The injection into the reals codes points and need not preserve order.
The example is Hausdorff and its own square already fails ccc.
The hypothesis is explicit so that the example does not assert the
existence of a Suslin line in ZFC. There is no posted MathOverflow answer, but a
comment there already proposes the same kind of consistent example: Reed's Moore
machine applied to a Suslin line. The space here is a different, direct construction:
the dense subspace of L × ℝ^ℕ of points whose second coordinate is eventually the
code of the first.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_288787

open Set TopologicalSpace

def Ccc (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (I : Type) (U : I → Set X), (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
    Pairwise (fun i j => Disjoint (U i) (U j)) → Countable I

theorem main : ∀ (L : Type) [LinearOrder L] [DenselyOrdered L] [Nontrivial L]
    [NoMinOrder L] [NoMaxOrder L] [TopologicalSpace L] [OrderTopology L],
    Ccc L → ¬ SeparableSpace L → (L ↪ ℝ) →
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ CompletelyRegularSpace X ∧
      Ccc X ∧ IsGδ (diagonal X) ∧ ¬ Ccc (X × X) := by sorry

end OMA.S_mo_288787

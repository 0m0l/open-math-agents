import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
MO 206075, first question, over a field. The Alexander datum on
homology is a filtration, not a preferred direct sum grading.
A homogeneous basis in the filtration sense is one in which every
filtration step is spanned by basis vectors belonging to that step.
The kernel has such a basis which can even be included in a homogeneous
basis of the ambient group. This works for the hat-to-plus map with
no assumption on the target filtration. Shift and truncate the finite
Alexander filtration on hat homology to levels 0,...,n. The conclusion
concerns existence of a compatible splitting, not compatibility with
any independently chosen splitting.
-/

namespace OMA.S_mo_206075

open Submodule

theorem main : ∀ {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W)
    (F : ℕ → Submodule k V) (n : ℕ), Monotone F → F n = ⊤ →
    ∃ B T : Set V, B ⊆ T ∧ LinearIndepOn k id T ∧
      span k B = LinearMap.ker f ∧ span k T = ⊤ ∧
      ∀ i ≤ n, span k (B ∩ (F i : Set V)) = LinearMap.ker f ⊓ F i ∧
                 span k (T ∩ (F i : Set V)) = F i := by
  sorry

end OMA.S_mo_206075

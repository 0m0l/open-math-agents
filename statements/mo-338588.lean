import Mathlib

/-!
A characterization without a Galois action. Take K = ℚℓ, V = Vℓ(A), b any
basis and i ranging over finite subextensions of the algebraic closure.
E i is the multiplicative monoid of actions of the actual endomorphisms
defined over i. It increases under extension, and composita give directedness.
The image after tensoring is exactly the K-span in the statement: a pure
tensor c ⊗ f acts by c • f, and all tensors are finite sums of these.

The test only uses invariant subspaces of the direct power of V with
dim(V) factors. It works over any base field, including when a Tate
isogeny theorem is unavailable. No semisimplicity is required.
-/
namespace OMA.S_mo_338588

theorem main : ∀ (K V ι d : Type) [Field K] [AddCommGroup V] [Module K V]
    [Nonempty ι] [Fintype d] (_b : Module.Basis d K V)
    (E : ι → Submonoid (Module.End K V)), Directed (· ≤ ·) E →
    ∀ x : Module.End K V, (∃ i, x ∈ Submodule.span K (E i : Set (Module.End K V))) ↔
      ∀ W : Submodule K (d → V),
        (∀ i, ∀ f ∈ E i, ∀ u ∈ W, (fun a => f (u a)) ∈ W) →
          ∀ u ∈ W, (fun a => x (u a)) ∈ W := by
  sorry
end OMA.S_mo_338588

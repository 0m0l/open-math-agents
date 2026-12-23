import Mathlib

/-!
Problem: mo-342181
Source: https://mathoverflow.net/questions/342181/generating-the-monoid-of-injective-endomorphisms-of-the-free-group
Credit: MathOverflow question; the finite overgroup assertion uses Takahasi's theorem.
See https://arxiv.org/abs/math/0610880 for algebraic extensions of free groups.

In rank two, the rank-two overgroups of the image of a monomorphism form a
finite set. A maximal chain of such overgroups gives a factorization into
embeddings with no intermediate rank-two image, up to automorphisms. The
monoid of injective endomorphisms is not finitely generated.
-/

namespace OMA.S_mo_342181

abbrev F := FreeGroup (Fin 2)

def overgroups (H : Subgroup F) : Set (Subgroup F) :=
  {K | H ≤ K ∧ Nonempty (K ≃* F)}

def primeImage (f : Monoid.End F) : Prop :=
  f.range ≠ ⊤ ∧ ∀ K ∈ overgroups f.range, K = f.range ∨ K = ⊤

def generators : Set (Monoid.End F) :=
  {f | Function.Injective f ∧ (Function.Surjective f ∨ primeImage f)}

theorem main :
    (∀ f : Monoid.End F, Function.Injective f → (overgroups f.range).Finite) ∧
    (∀ f : Monoid.End F, f ∈ Submonoid.closure generators ↔ Function.Injective f) ∧
    (∀ s : Finset (Monoid.End F), ¬ (∀ f : Monoid.End F,
      f ∈ Submonoid.closure (s : Set (Monoid.End F)) ↔ Function.Injective f)) := by
  sorry

end OMA.S_mo_342181

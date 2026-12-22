import Mathlib

/-!
# A Helly-type criterion for flags to lie in a common apartment (Tits building of GL(V))
Source: https://mathoverflow.net/questions/397109

The Tits building of `GL(V)`, `dim V = n`, has the flags (chains) of proper nonzero subspaces of `V`
as simplices, and its apartments correspond to bases of `V`: the apartment of a basis `b` consists of
the subspaces spanned by sub-families of `b`. A simplex lies in the apartment of `b` iff each of its
vertices is spanned by a subfamily of `b`.

Part 1: if `S` is a finite collection of simplices of this building such that any `n + 1` of
them lie in a common apartment, then all of them lie in a common apartment (over every field `K`,
in particular over the complex numbers). The proof does not use that the simplices are chains.

Part 2 (sharpness): for `n ≥ 2` the number `n + 1` cannot be replaced by `n`: there are `n + 1`
simplices (lines in general position) such that any `n` of them lie in a common apartment but
all `n + 1` do not.
-/

namespace OMA.S_mo_397109

/-- The subspace `X` is a vertex of the apartment of the basis `b`: it is spanned by part of `b`. -/
def AdaptedTo {K V κ : Type} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis κ K V) (X : Submodule K V) : Prop :=
  ∃ s : Set κ, X = Submodule.span K (b '' s)

theorem main : ∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V],
    (∀ (ι : Type) [Fintype ι] (F : ι → Finset (Submodule K V)),
      (∀ i, IsChain (· ≤ ·) (F i : Set (Submodule K V)) ∧ ∀ X ∈ F i, X ≠ ⊥ ∧ X ≠ ⊤) →
      (∀ J : Finset ι, J.card ≤ Module.finrank K V + 1 →
        ∃ (κ : Type) (b : Module.Basis κ K V), ∀ i ∈ J, ∀ X ∈ F i, AdaptedTo b X) →
      ∃ (κ : Type) (b : Module.Basis κ K V), ∀ i, ∀ X ∈ F i, AdaptedTo b X) ∧
    (2 ≤ Module.finrank K V →
      ∃ F : Fin (Module.finrank K V + 1) → Finset (Submodule K V),
        (∀ i, IsChain (· ≤ ·) (F i : Set (Submodule K V)) ∧ ∀ X ∈ F i, X ≠ ⊥ ∧ X ≠ ⊤) ∧
        (∀ J : Finset (Fin (Module.finrank K V + 1)), J.card ≤ Module.finrank K V →
          ∃ (κ : Type) (b : Module.Basis κ K V), ∀ i ∈ J, ∀ X ∈ F i, AdaptedTo b X) ∧
        ¬ ∃ (κ : Type) (b : Module.Basis κ K V), ∀ i, ∀ X ∈ F i, AdaptedTo b X) := by
  sorry

end OMA.S_mo_397109

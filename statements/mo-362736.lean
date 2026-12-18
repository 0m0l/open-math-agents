import Mathlib

/-!
# Is a closed connected semilattice of C(I) path-connected?

Source: https://mathoverflow.net/questions/362736 (Pietro Majer, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a subset `Γ` of the space of real functions is a ∧-semilattice if `f ∧ g ∈ Γ` for
all `f, g ∈ Γ`, where `f ∧ g` is the pointwise minimum. The source shows that a closed
connected sublattice of the bounded functions with the sup norm is path-connected, and asks:
is a closed connected ∧-semilattice `Γ` of `C([0,1])` path-connected?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `C([0,1])` is the space of continuous real functions on `[0,1]` with the sup norm. Mathlib's
  topology on `C(unitInterval, ℝ)` is the compact-open topology, which is the sup norm topology
  because `[0,1]` is compact. The infimum `f ⊓ g` in `C(unitInterval, ℝ)` is the pointwise
  minimum.
* Connected includes nonempty (Mathlib's `IsConnected`), as path-connected does. With the
  empty set allowed as connected, the question would have a trivial negative answer.

Not stated here: the second question of the source, whether the conclusion holds when `Γ` is
in addition compact. It is the special case of `main` for compact `Γ`.
-/

namespace OMA.S_mo_362736

/-- `Γ` is a ∧-semilattice of functions: it is closed under pointwise minimum. -/
def IsInfSemilattice (Γ : Set C(unitInterval, ℝ)) : Prop :=
  ∀ f ∈ Γ, ∀ g ∈ Γ, f ⊓ g ∈ Γ

theorem main :
    ∀ Γ : Set C(unitInterval, ℝ),
      IsClosed Γ → IsConnected Γ → IsInfSemilattice Γ → IsPathConnected Γ := by
  sorry

end OMA.S_mo_362736

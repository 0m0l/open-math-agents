import Mathlib

/-!
# Isomorphic free groups have bijective generating sets

Source: https://mathoverflow.net/questions/359195
Credit: @vince-gonzalez

The post recalls the classical statement that for free groups $F(X) \cong F(Y)$ holds if and only if
$|X| = |Y|$, notes that the usual proofs pass through abelianizations, and asks about the strength of
the axioms needed to prove it.

Formalized here is the classical statement itself, in both of the forms the post writes it: a
multiplicative isomorphism `FreeGroup X ≃* FreeGroup Y` exists exactly when a bijection `X ≃ Y`
exists, and equivalently exactly when the cardinals of `X` and `Y` agree. NOT captured: the question
the post is actually asking, which is which fragment of choice or which weak set theory suffices;
everything here is proved in Lean's ambient type theory with choice available.
-/

namespace OMA.S_mo_359195

theorem main : ∀ (X Y : Type),
    (Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Nonempty (X ≃ Y)) ∧
      (Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Cardinal.mk X = Cardinal.mk Y) := by
  sorry

end OMA.S_mo_359195

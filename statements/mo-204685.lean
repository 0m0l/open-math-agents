import Mathlib

/-!
# A matrix-valued self-cup product with no coboundary primitive

Source — https://mathoverflow.net/questions/204685

The question asks for an explicit coboundary primitive for twice the
self-cup of a matrix-valued 1-cocycle, with coefficients in the ordered
tensor product over the integers. Its displayed equation also writes
the cup cochain without the factor two. Both versions fail for the
trivial representation of the free abelian group of rank two on the
two-dimensional rational vector space.

The statement exhibits a 1-cocycle for the adjoint action of that
representation and denies the proposed cochain identity at both
coefficients. The adjoint action on the tensor product is trivial here,
so the first term of the coboundary is the cochain value at the second
argument. Comments on the page point out that graded commutativity holds
only up to the twist of the two tensor factors, so the claimed
skew-symmetry need not hold. No explicit counterexample is supplied there.
-/

namespace OMA.S_mo_204685

open scoped TensorProduct

theorem main :
    let G := Multiplicative (ℤ × ℤ)
    let A := Matrix (Fin 2) (Fin 2) ℚ
    let ρ : G →* Aˣ := 1
    ∃ u : G → A,
      (∀ s t, u (s * t) = u s + (ρ s : A) * u t * ((ρ s)⁻¹ : A)) ∧
      ∀ m : ℕ, (m = 1 ∨ m = 2) →
        ¬ ∃ f : G → A ⊗[ℤ] A, ∀ s t,
          m • (u s ⊗ₜ[ℤ] ((ρ s : A) * u t * ((ρ s)⁻¹ : A))) =
            f t - f (s * t) + f s := by
  sorry

end OMA.S_mo_204685

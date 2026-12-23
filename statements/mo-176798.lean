import Mathlib

/-!
# The function field analogy and absolute geometry

Source: https://mathoverflow.net/questions/176798
Credit: @Eloitor

Urs Schreiber asks which approach to absolute geometry gives a precise meaning
to ℤ ≃ 𝔽₁[X]. We use the answer of Connes and Consani, *On the metaphysics
of 𝔽₁*, https://arxiv.org/abs/2307.06748, Definition 5.1, Proposition 5.8(v)
and §6.1.1. They take the absolute base to be 𝕊. In their sense of a polynomial
ring, the coefficients come from the pointed monoid {0, 1} and the expansion
of 1 + 1 specifies the carry rule. This addresses the algebraic question in
the post, which also asks for survey references and possible applications.
-/

namespace OMA.S_mo_176798

/-- A polynomial over 𝕊 is encoded by the finite set of exponents with
coefficient 1. The empty set represents the zero polynomial. -/
def IsSGenerator {R : Type*} [Ring R] (x : R) : Prop :=
  Function.Bijective (fun s : Finset ℕ => ∑ i ∈ s, x ^ i)

/-- The integers with generator −2 realize the 𝕊-polynomial ring with carry
1 + 1 = X + X², and this presentation determines the pair up to isomorphism. -/
theorem main :
    IsSGenerator (-2 : ℤ) ∧
    (1 : ℤ) + 1 = (-2) + (-2) ^ 2 ∧
    ∀ (R : Type*) [Ring R] (x : R), IsSGenerator x → 1 + 1 = x + x ^ 2 →
      ∃ e : ℤ ≃+* R, e (-2) = x := by
  sorry

end OMA.S_mo_176798


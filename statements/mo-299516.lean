import Mathlib

/-!
# vector bundles on an algebraic torus

Source: https://mathoverflow.net/questions/299516
Credit: @aysms

The question: is every vector bundle on the algebraic torus `T = (𝔸¹ ∖ {0})^n` over an
algebraically closed field trivial? (The poster is primarily interested in characteristic zero;
the statement below is for every algebraically closed field, as asked.) The yes/no question is
stated in the affirmative.

Conventions. `T` is the affine scheme `Spec k[x₁^{±1}, …, x_n^{±1}]`, and its coordinate ring is
the group algebra `AddMonoidAlgebra k (Fin n → ℤ)` of `ℤ^n` (the monomial `x^a` for `a ∈ ℤ^n` is
the basis element at `a`). By Serre's correspondence on an affine scheme, vector bundles (locally
free sheaves of finite rank) are the finitely generated projective modules over the coordinate
ring, and the trivial ones are the free modules. So the question asks whether every finitely
generated projective `k[x₁^{±1}, …, x_n^{±1}]`-module is free.
-/

namespace OMA.S_mo_299516

/-- The coordinate ring `k[x₁^{±1}, …, x_n^{±1}]` of the torus `(𝔸¹ ∖ {0})^n`: the group algebra
of `ℤ^n` over `k`. -/
abbrev TorusRing (k : Type) [Field k] (n : ℕ) : Type :=
  AddMonoidAlgebra k (Fin n → ℤ)

/-- Over an algebraically closed field, every finitely generated projective module over
`k[x₁^{±1}, …, x_n^{±1}]` (every vector bundle on the torus) is free (trivial). -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (M : Type) [AddCommGroup M]
      [Module (TorusRing k n) M],
      Module.Finite (TorusRing k n) M → Module.Projective (TorusRing k n) M →
        Module.Free (TorusRing k n) M := by
  sorry

end OMA.S_mo_299516

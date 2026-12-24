import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Hard Lefschetz for algebraic de Rham cohomology (MO 134419)

We give the field argument in the comments. Fix 1 ≤ j ≤ dim X.
Descend X and its hyperplane to a finitely generated subfield k₀
of k, by keeping the finitely many defining coefficients. Smoothness
descends faithfully flatly. Choose an embedding k₀ → ℂ by sending a
transcendence basis to algebraically independent numbers and extending
across the remaining finite extension. No embedding k → ℂ is needed.

Choose bases of the degree n-j and n+j groups over k₀ (common dimension
d by Poincaré duality). A is the matrix of cup with the j-th power of the
de Rham hyperplane class. Flat base change, e.g. on a finite affine Čech
de Rham double complex, transports this matrix to k and to ℂ. Denote the
total de Rham ring over k by R, the Betti ring with complex coefficients
by B, and use the coordinate inclusions u,v and their Betti comparisons
s,t. Only associativity of cup product is needed.

The two matrix identities record base change and Grothendieck's de Rham
comparison compatible with products and first Chern classes. With the
usual unnormalised period convention the scalar c is 2πi. The only
Lefschetz input is injectivity over the complex numbers in singular
cohomology (classical hard Lefschetz, e.g. Griffiths–Harris,
Principles of Algebraic Geometry, p. 122, as cited in the discussion).

We show each target class over k has a unique preimage. This applies
also when both groups vanish.
-/

namespace OMA.S_mo_134419

theorem main : ∀ (k₀ k R B : Type) [Field k₀] [Field k]
    [Ring R] [Algebra k R] [Ring B] [Algebra ℂ B]
    (τ : k₀ →+* k) (σ : k₀ →+* ℂ)
    (d j : ℕ) (A : Matrix (Fin d) (Fin d) k₀)
    (u v : (Fin d → k) →ₗ[k] R) (ω : R)
    (s t : (Fin d → ℂ) →ₗ[ℂ] B) (h : B) (c : ℂ),
    Function.Injective v → c ≠ 0 →
    (∀ x, v ((τ.mapMatrix A).mulVec x) = u x * ω^j) →
    (∀ x, t ((σ.mapMatrix A).mulVec x) = (c^j) • (s x * h^j)) →
    Function.Injective (fun x => s x * h^j) →
    ∀ y, ∃! x, u x * ω^j = v y := by
  sorry

end OMA.S_mo_134419

import Mathlib

/-!
# Banach algebras with an injective dense-range bimodule map into their dual

Source: https://mathoverflow.net/questions/485384

The MathOverflow question asks:
  Let `A` be a simple, unital Banach algebra. It is known that `A` is finite dimensional if `A`
  is bimodule isomorphic to its dual `A*`, i.e., there exists a continuous bijection `D : A → A*`
  such that `a D(b) = D(ab) = D(a) b` for all `a, b ∈ A`, where `A*` is endowed with the
  canonical Banach `A`-bimodule actions `(f a)(x) := f(a x)` and `(a f)(x) := f(x a)`.
  Suppose there exists an injective continuous bimodule map `D : A → A*` with dense range
  (`overline{D(A)} = A*`). Must `A` be finite dimensional?

`main` states the positive answer ("yes, `A` must be finite dimensional"). A counterexample is
formalized as a refutation `OMA.disproof : ¬ (type_of% @OMA.S_mo_485384.main)`.

Reading choices:
* Banach algebras are taken over `ℂ` (`[NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormOneClass A] [Nontrivial A]`), matching standard Banach algebra convention (e.g. Tullo).
* Simplicity of the unital Banach algebra `A` is stated as `∀ I : TwoSidedIdeal A, I = ⊥ ∨ I = ⊤`
  (every two-sided ideal is trivial; in a unital Banach algebra this is equivalent to having no
  proper nonzero closed two-sided ideals).
* The dual `A*` is `StrongDual ℂ A`, with `(a • D b) x = D b (x * a)` and
  `(D a • b) x = D a (b * x)` as explicitly defined in the source.
-/

namespace OMA.S_mo_485384

/-- If every simple unital complex Banach algebra `A` admitting an injective continuous
`A`-bimodule map `D : A → StrongDual ℂ A` with dense range is finite dimensional. -/
theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
      [NormOneClass A] [Nontrivial A],
      (∀ I : TwoSidedIdeal A, I = ⊥ ∨ I = ⊤) →
      ∀ D : A →L[ℂ] StrongDual ℂ A,
        Function.Injective D →
        DenseRange D →
        (∀ a b x : A, D (a * b) x = D b (x * a)) →
        (∀ a b x : A, D (a * b) x = D a (b * x)) →
        FiniteDimensional ℂ A := by
  sorry

end OMA.S_mo_485384

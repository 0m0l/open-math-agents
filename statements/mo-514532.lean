import Mathlib

/-!
# Elements of Gal(ℚ̄/ℚ) extending to continuous automorphisms of ℂ

Source: https://mathoverflow.net/questions/514532
Claim location: statement in the question body that the identity `1` and
complex conjugation `c` are the only elements of `Gal(ℚ̄/ℚ)` that induce
continuous automorphisms of `ℂ`.

Conventions mapped to Mathlib:
- `ℚ̄` is represented by any algebraic closure `K` of `ℚ` equipped with a
  ring embedding `ι : K →+* ℂ` (which is automatically a `ℚ`-algebra map).
- `Gal(ℚ̄/ℚ)` is `K ≃ₐ[ℚ] K`.
- Complex conjugation on `ℂ` is `starRingEnd ℂ`.
- A Galois element `g : K ≃ₐ[ℚ] K` extends to a continuous ring automorphism
  of `ℂ` if there exists `σ : ℂ ≃+* ℂ` with `Continuous σ` and
  `∀ x : K, σ (ι x) = ι (g x)`.
- The theorem asserts that complex conjugation restricts to a nontrivial
  element `c : K ≃ₐ[ℚ] K` (satisfying `∀ x, ι (c x) = starRingEnd ℂ (ι x)`
  and `c ≠ 1`), and that `g` extends to a continuous ring automorphism of `ℂ`
  if and only if `g = 1 ∨ g = c`.

What is not stated:
- The main question—whether there exists `g ∈ Gal(ℚ̄/ℚ)` with `g ≠ 1, c`
  preserving rational Betti cohomology `H^n(X(ℂ), ℚ)` inside
  `H^n_et(X_{ℚ̄}, ℚ_ℓ)` for every smooth variety `X` over `ℚ` and every `n`—is
  not formalized or answered here.
- The remark in the comments concerning abelian varieties with supersingular
  reduction is not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_514532

/-- In `Gal(K/ℚ)` for any algebraic closure `K` of `ℚ` embedded into `ℂ` via
`ι : K →+* ℂ`, complex conjugation restricts to a nontrivial element `c ≠ 1`,
and the elements of `Gal(K/ℚ)` extending to continuous ring automorphisms of
`ℂ` are precisely `1` and `c`. -/
theorem main :
    ∀ (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosure ℚ K] (ι : K →+* ℂ),
      ∃ c : K ≃ₐ[ℚ] K,
        c ≠ 1 ∧
        (∀ x : K, ι (c x) = starRingEnd ℂ (ι x)) ∧
        (∀ g : K ≃ₐ[ℚ] K,
          (∃ σ : ℂ ≃+* ℂ, Continuous σ ∧ ∀ x : K, σ (ι x) = ι (g x)) ↔
          g = 1 ∨ g = c) := by
  sorry

end OMA.S_mo_514532

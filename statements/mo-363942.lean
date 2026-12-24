import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Natural Constructions of Commutative `L`-Algebras (MO 363942)

We formalize the characterization and canonical constructions of commutative algebras in the
category of `L`-modules (commutative `L`-algebras) over a commutative ring `R`, where `L` is an
`R`-Lie algebra acting by `R`-derivations (satisfying the Leibniz rule
`⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆`):

1. **Characterization via `Derivation R A A` & Invariant Subalgebra**: A `LieModule R L A`
   structure on a commutative `R`-algebra `A` satisfies the Leibniz rule if and only if it arises
   from a (unique) `R`-Lie algebra homomorphism `ρ : L →ₗ⁅R⁆ Derivation R A A`; in this case
   `⁅x, 1⁆ = 0` for all `x : L`, and the `L`-invariants `{a : A | ∀ x : L, ⁅x, a⁆ = 0}` form a
   `Subalgebra R A`.
2. **Canonical Polynomial / Symmetric `L`-Algebra (`MvPolynomial σ R`)**: For any finite index
   type `σ`, there is a unique (and injective) `R`-Lie algebra homomorphism
   `Φ : Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R)` extending
   linear endomorphisms to linear vector fields
   `Φ T (X j) = ∑ i, (T (Pi.single j 1) i) • X i`. Composing with any linear representation
   `L →ₗ⁅R⁆ Module.End R (σ → R)` turns `MvPolynomial σ R` into a commutative `L`-algebra.
3. **Product Closure**: Given commutative `L`-algebras `A` and `B`, `A × B` carries a canonical
   commutative `L`-algebra structure acting componentwise.
4. **Euler Derivation & Invariants**: Under the canonical `Module.End R (σ → R)`-action on
   `MvPolynomial σ R`, all constant polynomials `C r` are invariant while the identity
   endomorphism acts as the Euler derivation `Φ 1 (X j) = X j` (hence no coordinate `X j` is
   invariant when `Nontrivial R`).
-/

namespace OMA.S_mo_363942

theorem main :
    (∀ (R L A : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A],
      (∀ [LieRingModule L A] [LieModule R L A],
        (∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆) →
        (∀ x : L, ⁅x, (1 : A)⁆ = 0) ∧
        (∃! ρ : L →ₗ⁅R⁆ Derivation R A A, ∀ (x : L) (a : A), ρ x a = ⁅x, a⁆) ∧
        (∃ S : Subalgebra R A, (S : Set A) = {a : A | ∀ x : L, ⁅x, a⁆ = 0})) ∧
      (∀ ρ : L →ₗ⁅R⁆ Derivation R A A,
        ∃ (h1 : LieRingModule L A) (h2 : @LieModule R L A _ _ _ _ _ h1),
          (∀ (x : L) (a : A), @Bracket.bracket L A h1.toBracket x a = ρ x a) ∧
          (∀ (x : L) (a b : A),
            @Bracket.bracket L A h1.toBracket x (a * b) =
              @Bracket.bracket L A h1.toBracket x a * b +
              a * @Bracket.bracket L A h1.toBracket x b))) ∧
    (∀ (R σ : Type) [CommRing R] [Fintype σ] [DecidableEq σ],
      letI : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
      ∃! Φ : Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R),
        ∀ (T : Module.End R (σ → R)) (j : σ),
          Φ T (MvPolynomial.X j) = ∑ i : σ, (T (Pi.single j 1) i) • MvPolynomial.X i) ∧
    (∀ (R σ : Type) [CommRing R] [Fintype σ] [DecidableEq σ],
      letI : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing
      ∀ (Φ : Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R)),
        (∀ (T : Module.End R (σ → R)) (j : σ),
          Φ T (MvPolynomial.X j) = ∑ i : σ, (T (Pi.single j 1) i) • MvPolynomial.X i) →
        Function.Injective Φ ∧
        (∀ (T : Module.End R (σ → R)) (r : R), Φ T (MvPolynomial.C r) = 0) ∧
        (∀ j : σ, Φ (1 : Module.End R (σ → R)) (MvPolynomial.X j) = MvPolynomial.X j) ∧
        (∀ (L : Type) [LieRing L] [LieAlgebra R L] (ψ : L →ₗ⁅R⁆ Module.End R (σ → R)),
          ∃ ρ : L →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R),
            ∀ (x : L) (j : σ),
              ρ x (MvPolynomial.X j) = ∑ i : σ, (ψ x (Pi.single j 1) i) • MvPolynomial.X i)) ∧
    (∀ (R L A B : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
      [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (ρA : L →ₗ⁅R⁆ Derivation R A A) (ρB : L →ₗ⁅R⁆ Derivation R B B),
      ∃ ρ : L →ₗ⁅R⁆ Derivation R (A × B) (A × B),
        ∀ (x : L) (a : A) (b : B), ρ x (a, b) = (ρA x a, ρB x b)) := by
  sorry

end OMA.S_mo_363942

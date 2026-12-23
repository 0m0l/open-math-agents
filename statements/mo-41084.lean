import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# MathOverflow 41084 — Normalization of a localization is not a product of localizations

Addressing the discussion in MathOverflow 41084:
1. For any integral domain `R`, any `r ≥ 2`, and any family of nontrivial commutative rings
   `S : Fin r → Type`, there is no ring isomorphism `R ≃+* (∀ i : Fin r, S i)`, because `R` is
   a domain while a product of `r ≥ 2` nontrivial rings has nonzero zero-divisors. In particular,
   the normalization `A_p~` of a localization of an integral domain at a prime `p` is an integral
   domain and therefore cannot be isomorphic to `∏_i (A~)_{q_i}` whenever `r ≥ 2` primes `q_i`
   lie above `p`.
2. Concretely, for the nodal cubic curve `A = k[x, y] / (y² - x²(x + 1))` over any field `k`
   with `2 ≠ 0`, the normalization map `φ : A →+* k[t]` (`x ↦ t² - 1, y ↦ t(t² - 1)`) has two
   distinct maximal ideals `(t - 1)` and `(t + 1)` in `k[t]` lying above the singular maximal
   ideal `(x, y)` of `A`, and `k[t]` is a domain while the product of localizations
   `Localization.AtPrime (t - 1) × Localization.AtPrime (t + 1)` is not.
-/

namespace OMA.S_mo_41084

/-- The nodal cubic relation `Y² - X²(X + 1)` in `k[X_0, X_1]`. -/
noncomputable def nodalPoly (k : Type) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + 1)

/-- The coordinate ring `k[x, y] / (y² - x²(x + 1))` of the nodal cubic curve. -/
abbrev NodalRing (k : Type) [CommRing k] : Type :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span ({nodalPoly k} : Set (MvPolynomial (Fin 2) k))

/-- 1. No integral domain is ring-isomorphic to a product of `r ≥ 2` nontrivial rings.
2. For any field `k` with `(2 : k) ≠ 0`, there is a ring homomorphism `φ : NodalRing k →+* k[T]`
   (the normalization map `x ↦ T² - 1, y ↦ T(T² - 1)`) and two distinct prime ideals `q₁ ≠ q₂`
   of `k[T]` both contracting to the singular ideal `(x, y)` of `NodalRing k`, such that the
   domain `k[T]` is not ring-isomorphic to
   `Localization.AtPrime q₁ × Localization.AtPrime q₂`. -/
theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] (r : ℕ) (S : Fin r → Type)
        [∀ i, CommRing (S i)] [∀ i, Nontrivial (S i)],
      2 ≤ r → IsEmpty (R ≃+* (∀ i : Fin r, S i))) ∧
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      ∃ (φ : NodalRing k →+* Polynomial k)
        (q₁ q₂ : Ideal (Polynomial k)) (_ : q₁.IsPrime) (_ : q₂.IsPrime),
        q₁ ≠ q₂ ∧
        Ideal.comap φ q₁ = Ideal.comap φ q₂ ∧
        IsEmpty (Polynomial k ≃+*
          (Localization.AtPrime q₁ × Localization.AtPrime q₂))) := by
  sorry

end OMA.S_mo_41084

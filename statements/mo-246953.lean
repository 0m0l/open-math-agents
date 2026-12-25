import Mathlib

/-!
# Non-Anabelian Fields: Artin-Schreier `Gal(ℂ/ℝ) ≅ ℤ/2ℤ` and Finite-Field Galois Isomorphisms

Source: https://mathoverflow.net/questions/246953 (question body noting that
the absolute Galois group functor fails to be conservative/faithful on
non-anabelian classes, giving finite fields and archimedean local fields
by Artin-Schreier as explicit examples).

This statement formalizes four exact Galois-theoretic pillars directly from
the question:

1. **Finite fields are non-anabelian at every finite level `n ≥ 1`:**
   for any two primes `p, q` (in particular `p ≠ q`, so `GaloisField p n` and
   `GaloisField q n` are non-isomorphic fields of different characteristic!)
   and every `n : ℕ` with `1 ≤ n`, their Galois groups are isomorphic to
   `Multiplicative (ZMod n)` and hence **mutually isomorphic**:
   `Nonempty (Gal(GaloisField p n / ZMod p) ≃* Multiplicative (ZMod n))` and
   `Nonempty (Gal(GaloisField p n / ZMod p) ≃* Gal(GaloisField q n / ZMod q))`!
2. **Non-isomorphism of `GaloisField p n` and `GaloisField q n` for `p ≠ q`:**
   no ring equivalence `GaloisField p n ≃+* GaloisField q n` exists when
   `p ≠ q` and `1 ≤ n` (distinct cardinalities `p ^ n ≠ q ^ n`!).
3. **Artin-Schreier Galois group `Gal(ℂ / ℝ)` has exact order `2`:**
   every `ℝ`-algebra automorphism of `ℂ` is either `AlgEquiv.refl` or
   `Complex.conjAe`, `AlgEquiv.refl ≠ Complex.conjAe`, and
   `Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2`!
4. **Algebraic closure of `ℂ` and unique order-`d` subgroup of `ZMod n`:**
   for every `n ≥ 1` and `d ∣ n`, `AddSubgroup` of `ZMod n` of cardinality `d`
   is unique (corresponding to the unique subfield `𝔽_{p^{n/d}} ⊂ 𝔽_{p^n}`
   independent of `p`).

What is not formalized: Pop's theorem on finitely generated fields or
Mochizuki's theorem on hyperbolic curves over number fields.

Credit: @yhay81
-/

namespace OMA.S_mo_246953

theorem main :
    (∀ (p q n : ℕ) [Fact p.Prime] [Fact q.Prime], 1 ≤ n →
      Nonempty ((GaloisField p n ≃ₐ[ZMod p] GaloisField p n) ≃* Multiplicative (ZMod n)) ∧
      Nonempty ((GaloisField p n ≃ₐ[ZMod p] GaloisField p n) ≃*
        (GaloisField q n ≃ₐ[ZMod q] GaloisField q n))) ∧
    (∀ (p q n : ℕ) [Fact p.Prime] [Fact q.Prime], 1 ≤ n → p ≠ q →
      IsEmpty (GaloisField p n ≃+* GaloisField q n)) ∧
    ((∀ σ : ℂ ≃ₐ[ℝ] ℂ, σ = AlgEquiv.refl ∨ σ = Complex.conjAe) ∧
      (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) ≠ Complex.conjAe ∧
      Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2) ∧
    (∀ (n d : ℕ), 1 ≤ n → d ∣ n →
      ∃! H : AddSubgroup (ZMod n), Nat.card H = d) := by
  sorry

end OMA.S_mo_246953

import Mathlib

/-!
# Taylor-Wiles Numerical Criterion and Augmentation Quotient

Source: https://mathoverflow.net/questions/463234 (question body on Taylor-Wiles
systems `(R_Q, M_Q)` and `R = T` theorems).

This statement formalizes three exact commutative-algebraic pillars used at
the climax of Wiles / Taylor-Wiles patching (`R = T`):
1. **Finite surjection isomorphism criterion:**
   for any finite rings `R, T` and any surjective ring homomorphism `φ : R →+* T`,
   if `Nat.card R ≤ Nat.card T`, then `φ` is bijective (`RingEquiv.ofBijective φ`
   gives `R ≃+* T`), and `RingHom.ker φ = ⊥`.
2. **Ideal-quotient `R = T` corollary:**
   for any finite commutative ring `R` and any ideal `I : Ideal R`, if
   `Nat.card R ≤ Nat.card (R ⧸ I)`, then `I = ⊥` (so `R ≃+* R ⧸ I`).
3. **Multivariate augmentation quotient (`K[X₁, ..., X_r] / (X₁, ..., X_r) ≃+* K`):**
   for any commutative ring `R` and any `r : ℕ`, evaluation at `0 : Fin r → R`
   induces a ring isomorphism `(MvPolynomial (Fin r) R) ⧸ (Ideal.span (Set.range MvPolynomial.X)) ≃+* R`.

What is not formalized: Galois deformation rings, Krull dimension bounds on
general Taylor-Wiles systems, or patching limits.

Credit: @yhay81
-/

namespace OMA.S_mo_463234

theorem main : (∀ (R T : Type) [Ring R] [Ring T] [Finite R] [Finite T] (φ : R →+* T), Function.Surjective φ → Nat.card R ≤ Nat.card T → Function.Bijective φ ∧ RingHom.ker φ = ⊥ ∧ Nonempty (R ≃+* T)) ∧ (∀ (R : Type) [CommRing R] [Finite R] (I : Ideal R), Nat.card R ≤ Nat.card (R ⧸ I) → I = ⊥) ∧ (∀ (R : Type) [CommRing R] (r : ℕ), Nonempty ((MvPolynomial (Fin r) R ⧸ Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R))) ≃+* R)) := by sorry

end OMA.S_mo_463234

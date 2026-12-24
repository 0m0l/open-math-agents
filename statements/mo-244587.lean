import Mathlib

/-!
# Algebraic de Rham Cohomology of `𝔸¹_k` in Characteristic `0` vs Characteristic `p > 0`

Source: https://mathoverflow.net/questions/244587 (question body noting that
naive algebraic de Rham cohomology of a smooth non-proper variety in char
`p > 0` is in general infinite-dimensional; comment `[0]` clarifying that the
infinite-dimensionality comes from the positive characteristic itself, unlike
characteristic `0` where `H^*_dR(𝔸¹_k) = k`).

This statement formalizes the exact computation of both `H⁰_dR(𝔸¹_k)` and
`H¹_dR(𝔸¹_k)` for the algebraic de Rham complex `d : k[X] →ₗ[k] k[X]`:

1. **Characteristic `0` (`H⁰ = k`, `H¹ = 0`):**
   - `d : k[X] →ₗ[k] k[X]` is **surjective** (every polynomial has an
     antiderivative, so `H¹_dR(𝔸¹_k) = coker d = 0`!),
   - `ker d` equals the `1`-dimensional constant subspace `range Polynomial.C`
     (so `dim_k H⁰_dR(𝔸¹_k) = 1`, finite-dimensional!).
2. **Characteristic `p > 0` (BOTH `H⁰_dR(𝔸¹_k)` AND `H¹_dR(𝔸¹_k)` are infinite-dimensional!):**
   - `ker d` contains the infinitely many `k`-linearly independent monomials
     `n ↦ X ^ (p * n)` (in fact `f ∈ ker d ↔ ∀ m, ¬ (p ∣ m) → f.coeff m = 0`,
     so `H⁰_dR(𝔸¹_k) = k[X^p]` is infinite-dimensional!),
   - `d.range` contains NO polynomial with a nonzero coefficient at degree
     `p * n + (p - 1)` (`∀ f n, (f.derivative).coeff (p * n + (p - 1)) = 0`), so
     the images of `n ↦ X ^ (p * n + (p - 1))` in `coker d = H¹_dR(𝔸¹_k)` are
     **`k`-linearly independent** (`¬ Module.Finite k (k[X] ⧸ d.range)` —
     strictly infinite-dimensional even for the simplest affine variety `𝔸¹_k`!!).

What is not formalized: Berthelot's rigid cohomology, log de Rham-Witt
complexes, or compactifications of higher-dimensional varieties in char `p`.

Credit: @yhay81
-/

namespace OMA.S_mo_244587

theorem main :
    (∀ (k : Type) [Field k] [CharZero k],
      Function.Surjective (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) ∧
      (∀ f : Polynomial k, f.derivative = 0 ↔ ∃ c : k, f = Polynomial.C c)) ∧
    (∀ (k : Type) [Field k] (p : ℕ) [CharP k p], Nat.Prime p →
      (∀ f : Polynomial k, f.derivative = 0 ↔ ∀ m : ℕ, ¬ (p ∣ m) → f.coeff m = 0) ∧
      (∀ f : Polynomial k, ∀ n : ℕ, f.derivative.coeff (p * n + (p - 1)) = 0) ∧
      LinearIndependent k (fun n : ℕ ↦ (⟨Polynomial.X ^ (p * n),
        by
          show (Polynomial.X ^ (p * n) : Polynomial k).derivative = 0
          rw [Polynomial.derivative_X_pow]
          simp [CharP.cast_eq_zero k p]⟩ :
        LinearMap.ker (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k))) ∧
      LinearIndependent k (fun n : ℕ ↦
        Submodule.Quotient.mk (p := LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k))
          (Polynomial.X ^ (p * n + (p - 1))))) := by
  sorry

end OMA.S_mo_244587

import Mathlib

/-!
# Iwasawa Algebra Congruences and `ℤ_p^2`-Extension Quotients

Source: https://mathoverflow.net/questions/67779 (question body on Katz's and
Perrin-Riou's two-variable `p`-adic `L`-functions as `p`-adic measures on
`Gal(K_∞ / K) ≅ ℤ_p^2`).

This statement formalizes four exact `p`-adic/Iwasawa-algebraic pillars:

1. **Exact binomial `p`-divisibility `p ∣ Nat.choose (p ^ n) k` for `0 < k < p ^ n`.**
2. **Exact Frobenius identity `(1 + X) ^ (p ^ n) = 1 + X ^ (p ^ n)` in `(ZMod p)[X]`.**
3. **Finite layer cardinality `|ZMod (p ^ n) × ZMod (p ^ n)| = p ^ (2 * n)` and projection kernel `p ^ n`.**
4. **Ultrametric non-archimedean bound on finite Riemann sums in `ℤ_[p]`.**

What is not formalized: Katz's Eisenstein-series measure, Perrin-Riou's
two-variable `p`-adic `L`-function, or transcendental `p`-adic periods `Ω_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_67779

theorem main :
    (∀ (p : ℕ), p.Prime → ∀ (n k : ℕ), 0 < k → k < p ^ n →
      p ∣ Nat.choose (p ^ n) k) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      ((1 : Polynomial (ZMod p)) + Polynomial.X) ^ (p ^ n) = 1 + Polynomial.X ^ (p ^ n)) ∧
    (∀ (p n : ℕ), 1 ≤ p →
      Nat.card (ZMod (p ^ n) × ZMod (p ^ n)) = p ^ (2 * n) ∧
      Function.Surjective (Prod.fst : ZMod (p ^ n) × ZMod (p ^ n) → ZMod (p ^ n)) ∧
      Nat.card (RingHom.ker (RingHom.fst (ZMod (p ^ n)) (ZMod (p ^ n)))) = p ^ n) ∧
    (∀ (p : ℕ) [Fact p.Prime] (ι : Type) (s : Finset ι) (f : ι → ℤ_[p]) (C : ℝ),
      0 ≤ C → (∀ i ∈ s, ‖f i‖ ≤ C) → ‖∑ i ∈ s, f i‖ ≤ C) := by
  sorry

end OMA.S_mo_67779

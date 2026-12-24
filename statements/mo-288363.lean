import Mathlib

/-!
# Igusa Tower, Hasse Invariant `E_{p-1} ≡ 1 (mod p)`, and Katz `p`-adic Modular Form Weight Shifts

Source: https://mathoverflow.net/q/288363 (question body on the Igusa tower
over the ordinary locus where the Hasse invariant is non-vanishing, and
comment `[0]` noting Hida's use of the Igusa tower to trivialize the line
bundle of modular forms of suitable integer weight).

This statement formalizes four exact arithmetic/power-series pillars of the
Hasse invariant and Katz's `p`-adic modular forms modulo `p^n`:

1. Classical `q`-expansion of `E_{p-1}(q) = 1 - (2(p-1)/B_{p-1}) ∑_{m≥1} σ_{p-2}(m) q^m`:
   using von Staudt-Clausen for every prime `p ≥ 5`, `p ∣ B_{p-1}.den` and
   `p * B_{p-1} ≡ -1 (mod p)`, equivalently the normalized factor
   `-2(p-1)/B_{p-1}` has `p`-adic valuation `≥ 1` (`p` divides its numerator
   and not its denominator), hence `E_{p-1} ≡ 1 (mod p)` in `q`-expansions!
   We state the exact `padicValRat` identity via `bernoulli`:
   for every prime `p ≥ 5`, `p ∣ (bernoulli (p - 1)).den` and
   `¬ p ∣ (bernoulli (p - 1)).num`, so the normalized coefficient
   `c_p := (-2 * (p - 1 : ℚ)) / bernoulli (p - 1)` lies in `p * ℤ_(p)`
   (`padicValRat p c_p ≥ 1`).
2. `p`-adic lifting lemma (Hida/Katz weight trivialization mod `p^n`):
   for every prime `p`, every `n ≥ 1`, and any commutative ring `R`, if
   `a ≡ 1 (mod p)` (i.e., `a = 1 + p * t`), then
   `a ^ (p ^ (n - 1)) ≡ 1 (mod p ^ n)` (i.e., `(p : R) ^ n ∣ a ^ (p ^ (n - 1)) - 1`)!
   Consequently, if `E` is a formal power series `E ∈ 1 + p * R[[q]]`, then
   `E ^ (p ^ (n - 1)) ≡ 1 (mod p ^ n)` coefficientwise in `R[[q]]`!
3. Weight-shift congruence on `ZMod (p^n)` (the Igusa tower congruence
   between modular forms of weight `k` and `k + p^{n-1}(p-1)`):
   for every prime `p ≥ 3` and `n ≥ 1`, the weight character
   `u ↦ u ^ (p ^ (n - 1) * (p - 1))` on `(ZMod (p ^ n))ˣ` is identically `1`
   (Euler's theorem, `φ(p^n) = p^{n-1}(p-1)`).
4. Invertibility of the Hasse invariant in `O_ord = R[1/A]` and finite-level
   Igusa Galois group `(ZMod (p^n))ˣ`:
   `Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1)` for `n ≥ 1`, and for any
   power series `E` with `coeff 0 E = 1`, `E` is a unit in `R[[q]]` with
   inverse congruent to `1 (mod p^n)` whenever `E ≡ 1 (mod p^n)`.

What is not formalized: the scheme-theoretic moduli problem of the Igusa
tower `Ig_n → X_ord` or Andreatta-Iovita-Pilloni's overconvergent `T`-adic
modular forms sheaf.

Credit: @yhay81
-/

namespace OMA.S_mo_288363

theorem main :
    (∀ (p : ℕ), Nat.Prime p → 5 ≤ p →
      ¬ (p : ℤ) ∣ (bernoulli (p - 1)).num ∧
      p ∣ (bernoulli (p - 1)).den ∧
      ∃ r s : ℤ, ¬ (p : ℤ) ∣ s ∧
        (-2 * ((p - 1 : ℕ) : ℚ)) / bernoulli (p - 1) = (p : ℚ) * ((r : ℚ) / (s : ℚ))) ∧
    (∀ (R : Type) [CommRing R] (p : ℕ), Nat.Prime p →
      ∀ (n : ℕ), 1 ≤ n →
        (∀ a : R, (p : R) ∣ a - 1 → (p : R) ^ n ∣ a ^ (p ^ (n - 1)) - 1) ∧
        (∀ (f : PowerSeries R),
          (∀ m : ℕ, (p : R) ∣ PowerSeries.coeff m (f - 1)) →
          ∀ m : ℕ, (p : R) ^ n ∣ PowerSeries.coeff m (f ^ (p ^ (n - 1)) - 1))) ∧
    (∀ (p : ℕ), Nat.Prime p → ∀ (n : ℕ), 1 ≤ n →
      Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1) ∧
      ∀ u : (ZMod (p ^ n))ˣ, u ^ (p ^ (n - 1) * (p - 1)) = 1) ∧
    (∀ (R : Type) [CommRing R] (p n : ℕ) (E : PowerSeries R),
      PowerSeries.coeff 0 E = 1 →
      (∃ U : PowerSeries R, E * U = 1 ∧ U * E = 1 ∧
        ((∀ m : ℕ, (p : R) ^ n ∣ PowerSeries.coeff m (E - 1)) →
          ∀ m : ℕ, (p : R) ^ n ∣ PowerSeries.coeff m (U - 1)))) := by
  sorry

end OMA.S_mo_288363

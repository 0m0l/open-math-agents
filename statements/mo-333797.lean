import Mathlib

/-!
# Vatsal Congruences of `p`-adic `L`-Functions: Untwisted Counterexample and Twisted Converse

Source: https://mathoverflow.net/q/333797 (question body asking for a converse
to Vatsal's congruence theorem `a_n(f) ≡ a_n(g) (mod pi^r) ⇒ L_p(f, s) ≡ L_p(g, s) (mod pi^r)`,
and comment `[1]` answering that the untwisted converse fails without
considering twists by Dirichlet characters).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[1]`:

1. Vatsal congruence preservation (forward direction): for any commutative ring
   `R`, ideal `I : Ideal R`, finite index set `S : Finset ι`, weights `w : ι → R`,
   and twist `chi : ι → R`, if `a n - b n ∈ I` for all `n ∈ S`, then
   `(∑ n ∈ S, w n * chi n * a n) - (∑ n ∈ S, w n * chi n * b n) ∈ I`.
2. Failure of the untwisted converse (comment `[1]`): for every prime `p ≥ 5`
   and `r ≥ 1`, there exist distinct normalized sequences `a, b : Fin 4 → ℤ`
   (`a 0 = b 0 = 0`, `a 1 = b 1 = 1`) such that `∑ n, a n = ∑ n, b n` (matching
   untwisted special values identically, hence also `mod p^r`), yet
   `¬ ((p ^ r : ℤ) ∣ a 2 - b 2)`.
3. Converse WITH all additive character twists (discrete Fourier inversion on
   `ZMod M` over `ℂ`): for any `M ≥ 1` and `a, b : Fin M → ℂ`, if for every
   `k : Fin M`,
   `∑ n : Fin M, exp(2 pi i k n / M) * a n = ∑ n : Fin M, exp(2 pi i k n / M) * b n`,
   then `a = b`!
4. Converse modulo `p^r` via twisted congruence (using a primitive `M`-th root
   of unity `zeta` in a commutative ring `R` where `M` is a unit, modeling
   `O_K / (pi^r)` for `gcd(M, p) = 1`): if `∑ n : Fin M, zeta^(k*n) * (a n - b n) = 0`
   for all `k : Fin M`, then `a = b`!

What is not formalized: Vatsal's Duke Math. J. (1999) theorem on canonical
periods of modular forms, or the construction of Mazur-Tate-Teitelbaum `p`-adic
`L`-functions for cuspidal newforms.

Credit: @yhay81
-/

namespace OMA.S_mo_333797

theorem main :
    (∀ (R : Type) [CommRing R] (I : Ideal R) (ι : Type) (S : Finset ι)
        (w χ a b : ι → R),
      (∀ n ∈ S, a n - b n ∈ I) →
      (∑ n ∈ S, w n * χ n * a n) - (∑ n ∈ S, w n * χ n * b n) ∈ I) ∧
    (∀ (p r : ℕ), Nat.Prime p → 1 ≤ r →
      ∃ a b : Fin 4 → ℤ,
        a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 1 ∧ b 1 = 1 ∧
        (∑ n : Fin 4, a n) = (∑ n : Fin 4, b n) ∧
        ¬ (((p ^ r : ℕ) : ℤ) ∣ a 2 - b 2)) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ (a b : Fin M → ℂ),
      (∀ k : Fin M,
        ∑ n : Fin M, Complex.exp (2 * Real.pi * Complex.I * ((k.1 * n.1 : ℕ) : ℂ) / (M : ℂ)) * a n =
        ∑ n : Fin M, Complex.exp (2 * Real.pi * Complex.I * ((k.1 * n.1 : ℕ) : ℂ) / (M : ℂ)) * b n) →
      a = b) ∧
    (∀ (R : Type) [CommRing R] (M : ℕ) (ζ : R),
      1 ≤ M → IsUnit (M : R) → ζ ^ M = 1 →
      (∀ d : ℕ, 0 < d → d < M → IsUnit (ζ ^ d - 1)) →
      ∀ (a b : Fin M → R),
        (∀ k : Fin M,
          ∑ n : Fin M, ζ ^ (k.1 * n.1) * a n =
          ∑ n : Fin M, ζ ^ (k.1 * n.1) * b n) →
        a = b) := by
  sorry

end OMA.S_mo_333797

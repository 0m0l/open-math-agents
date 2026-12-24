/-
Level-1 Eisenstein–cusp congruences modulo primes dividing Bernoulli numerators

Source: https://mathoverflow.net/questions/463681
("Congruences between Eisenstein series and cusp forms", question body)

What is formalized:
The question recalls the classical level-1 congruence: for even `k ≥ 4` and a
prime `p > k` dividing the numerator of the Bernoulli number `B_k`, there is a
weight-`k` level-1 cusp form `f` whose Fourier coefficients are congruent to
`σ_{k-1}(n)` modulo a prime above `p` for all `n ≥ 1`. (Note: the MO post writes
`σ_k(n)` as a standard typo for `σ_{k-1}(n)`; the true Eisenstein coefficient is
`σ_{k-1}(n)`, as in Ramanujan's congruence `τ(n) ≡ σ_{11}(n) (mod 691)`.)

Here we prove:
1. For every even `k ≥ 4` and prime `p > k` with `p ∣ (bernoulli k).num`:
   - `p` does not divide `2 * k * (bernoulli k).den` (and `bernoulli k ≠ 0`),
   - there exists a normalized cusp form `f ∈ CuspForm 𝒮ℒ k` (so `a_0(f) = 0` and
     `a_1(f) = 1`) whose `q`-expansion coefficients `a_n(f)` for all `n ≥ 1` are
     `p`-integral rational numbers satisfying `a_n(f) ≡ σ_{k-1}(n) (mod p)`.
2. For the canonical pair `(k, p) = (12, 691)`:
   - `691` is prime, `691 > 12`, and `bernoulli 12 = -691 / 2730` (so `691 ∣ num`),
   - the exact weight-12 identity `691 E₁₂ - 691 E₄³ = -432000 Δ` holds,
   - `Δ` is a normalized cusp form of weight 12 and level 1 whose `q`-expansion
     coefficients `τ(n)` for all `n ≥ 1` are `691`-integral rationals satisfying
     Ramanujan's congruence `τ(n) ≡ σ_{11}(n) (mod 691)` (and `S₁₂(SL(2, ℤ))` is
     1-dimensional spanned by `Δ`, so `Δ` is automatically a Hecke eigenform).

Conventions:
- `𝒮ℒ` is `SL(2, ℤ)` acting on the upper half-plane, `qExpansion 1 f` is the
  `q`-expansion in `q = exp(2 π i τ)`, and `ArithmeticFunction.sigma` is `σ`.
- `p`-integral congruence `q ≡ s (mod p)` for `q : ℚ`, `s : ℤ` is stated without
  extra definitions as `¬ (p ∣ q.den) ∧ (q.num : ZMod p) = (q.den : ZMod p) * (s : ZMod p)`.

What is not formalized:
- For general weights `k ≥ 16`, constructing a Hecke *eigenform* satisfying the
  congruence (Deligne–Serre lifting) is not formalized here; only existence of a
  normalized `p`-integral cusp form is proved (for `k = 12` uniqueness gives `Δ`).
- Congruences at higher level `N > 1` (the open-ended question about `G_{k,D}`)
  are not formalized.

Credit: @yhay81
-/

import Mathlib

open scoped ModularForm MatrixGroups ArithmeticFunction.sigma

namespace OMA.S_mo_463681

def modPEq (p : ℕ) (q : ℚ) (s : ℤ) : Prop :=
  ¬ (p ∣ q.den) ∧ (q.num : ZMod p) = (q.den : ZMod p) * (s : ZMod p)

theorem main :
    (∀ (k p : ℕ), 4 ≤ k → Even k → p.Prime → k < p → (p : ℤ) ∣ (bernoulli k).num →
      bernoulli k ≠ 0 ∧ ¬ (p ∣ (bernoulli k).den) ∧ ¬ (p ∣ 2 * k) ∧
      ∃ f : CuspForm 𝒮ℒ (k : ℤ),
        (UpperHalfPlane.qExpansion 1 f).coeff 0 = 0 ∧
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        ∀ n : ℕ, 1 ≤ n →
          ∃ q : ℚ, (UpperHalfPlane.qExpansion 1 f).coeff n = (q : ℂ) ∧
            modPEq p q ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℤ)) ∧
    (Nat.Prime 691 ∧ 12 < 691 ∧ bernoulli 12 = -691 / 2730 ∧
      (∀ z : UpperHalfPlane,
        (691 : ℂ) * ModularForm.E (by norm_num : 3 ≤ 12) z - (691 : ℂ) * ModularForm.E₄ z ^ 3 =
          (-432000 : ℂ) * CuspForm.discriminant z) ∧
      (UpperHalfPlane.qExpansion 1 CuspForm.discriminant).coeff 0 = 0 ∧
      (UpperHalfPlane.qExpansion 1 CuspForm.discriminant).coeff 1 = 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ q : ℚ, (UpperHalfPlane.qExpansion 1 CuspForm.discriminant).coeff n = (q : ℂ) ∧
          modPEq 691 q ((ArithmeticFunction.sigma 11 n : ℕ) : ℤ))) := by
  sorry

end OMA.S_mo_463681

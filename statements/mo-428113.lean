import Mathlib

/-!
# gcd of the theta-series coefficients of the Leech lattice is 65520
Source: https://mathoverflow.net/questions/428113

The asker observes that the non-constant coefficients of the theta series of the Leech lattice,
`65520/691 * (sigma_11(m) - tau(m))` (the displayed formula in the question, with `tau` the Ramanujan
tau function), have greatest common divisor exactly `65520`.
Here `tau m` is the `m`-th `q`-expansion coefficient of Mathlib's modular discriminant `Delta = eta^24`.
Claim: these numbers are integers (so the displayed formula really is a theta series) and a
(possibly negative) integer divides all of them if and only if it divides `65520`, i.e. their gcd
is `65520`.  This includes the Ramanujan congruence `tau(m) = sigma_11(m) mod 691`.
The Leech-lattice theta series formula itself is taken from the question (classical).
-/

open ArithmeticFunction.sigma

namespace OMA.S_mo_428113

/-- The Ramanujan tau function: `m`-th coefficient of the `q`-expansion of the discriminant. -/
noncomputable def tau (m : ℕ) : ℂ := (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff m

theorem main : ∃ N : ℕ → ℤ,
    (∀ m : ℕ, 1 ≤ m → (N m : ℂ) = 65520 / 691 * ((ArithmeticFunction.sigma 11 m : ℂ) - tau m)) ∧
    ∀ d : ℤ, (∀ m : ℕ, 1 ≤ m → d ∣ N m) ↔ d ∣ 65520 := by
  sorry

end OMA.S_mo_428113

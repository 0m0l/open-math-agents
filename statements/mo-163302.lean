import Mathlib

/-!
# Modular transformation of q-Pochhammer symbols
Source: https://mathoverflow.net/questions/163302

The asker wants to know whether q-Pochhammer symbols `(a;q) = prod_{k>=0} (1 - a q^k)`, with
`q = e^(2 pi i z)`, satisfy a modular transformation law relating `z` and `-1/z`.
A single symbol `(a;q)` has no simple law, but the Jacobi theta product
`(a;q)(q/a;q)(q;q)` does: with `q = e(z)`, `a = e(u)`, `q' = e(-1/z)`, `a' = e(u/z)` one has
`(a';q')(q'/a';q')(q';q') = (-i z)^(1/2) exp(pi i (u + (1-z)/2)^2 / z) (a;q)(q/a;q)(q;q)`.
This is the transformation law of the Jacobi theta function written in product form (it needs the
Jacobi triple product).
-/

namespace OMA.S_mo_163302

open Complex Real

theorem main : ∀ (z u q q' a a' : ℂ), 0 < z.im →
    q = cexp (2 * π * I * z) → q' = cexp (2 * π * I * (-1 / z)) →
    a = cexp (2 * π * I * u) → a' = cexp (2 * π * I * (u / z)) →
    (∏' k : ℕ, (1 - a' * q' ^ k)) * (∏' k : ℕ, (1 - q' ^ (k + 1) / a')) *
        (∏' k : ℕ, (1 - q' ^ (k + 1))) =
      (-I * z) ^ (1 / 2 : ℂ) * cexp (π * I * (u + (1 - z) / 2) ^ 2 / z) *
        ((∏' k : ℕ, (1 - a * q ^ k)) * (∏' k : ℕ, (1 - q ^ (k + 1) / a)) *
          (∏' k : ℕ, (1 - q ^ (k + 1)))) := by
  sorry

end OMA.S_mo_163302

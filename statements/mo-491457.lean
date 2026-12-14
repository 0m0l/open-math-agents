import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Does `π ≡ 1 (mod 2(1+i))` with `N(π) = p` single out the Frobenius of `y² = x³ - x`?

Source: https://mathoverflow.net/questions/491457, question body. For `E : y² = x³ - x`, with
CM by `ℤ[i]`, the asker notes that of the two roots of `x² + a_p x + p = 0` (both of norm `p`)
only one is the Frobenius `π_p`, and states that for ordinary primes `p` the correct choice is
determined by the congruence `π_p ≡ 1 (mod 2(1+i))` together with `N(π_p) = p`, and that this
uniquely selects `π_p`.
Credit: @yhay81

Conventions. `ℤ[i]` is Mathlib's `GaussianInt`, `i` is `Zsqrtd.sqrtd`, and `N` is
`Zsqrtd.norm`. The ordinary primes of `y² = x³ - x` are the primes `p ≡ 1 (mod 4)`.

Stated here, as the claim to be checked: for every prime `p ≡ 1 (mod 4)` there is exactly one
`π ∈ ℤ[i]` with `N(π) = p` and `π ≡ 1 (mod 2(1+i))`.

Not stated: the counting formula `|E(𝔽_p)| = N(π_p - 1)`, and the question's actual ask (an
analogous congruence for other CM curves).
-/

namespace OMA.S_mo_491457

/-- The congruence and norm conditions single out one Gaussian integer for every ordinary
prime `p` of `y² = x³ - x`. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ∃! π : GaussianInt, π.norm = p ∧ (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) ∣ π - 1 := by
  sorry

end OMA.S_mo_491457

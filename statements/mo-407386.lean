import Mathlib.Data.ZMod.Basic

/-!
# The congruence `a_ℓ ≡ χ(ℓ) + ℓ χ(ℓ)⁻¹ (mod 25)` for the curve 11A3, for primes `ℓ < 60`

Source: https://mathoverflow.net/questions/407386, question body (the question has no
answer). Asking about congruences and `μ`-invariants for the elliptic curve
`E = 11A3 : y² + y = x³ - x²` at `p = 5`, the asker displays the congruence
`a_ℓ ≡ χ(ℓ) + ℓ χ(ℓ)⁻¹ (mod 25)`, where `a_ℓ = ℓ + 1 - |E(𝔽_ℓ)|` and
`χ : (ℤ/11)ˣ → (ℤ/25)ˣ` is the character with `χ(2) = 6`.
Credit: @yhay81

Conventions. `pts ℓ` counts the affine solutions `(x, y) ∈ {0, …, ℓ-1}²` of
`y² + y + x² ≡ x³ (mod ℓ)`, so `|E(𝔽_ℓ)| = pts ℓ + 1` (one point at infinity) for ℓ ≠ 11.
Since `2` generates `(ℤ/11)ˣ`, `χ(ℓ) = 6ᵏ` for any `k` with `2ᵏ ≡ ℓ (mod 11)`; as `6⁵ ≡ 1
(mod 25)`, `χ(ℓ)⁻¹ = 6^(4k)`.

Stated here: for every prime `ℓ < 60` with `ℓ ≠ 11` and every `k < 10` with
`2ᵏ ≡ ℓ (mod 11)`, `(ℓ + 1) - |E(𝔽_ℓ)| ≡ 6ᵏ + ℓ · 6^(4k) (mod 25)`.

Not stated: the congruence for all primes `ℓ` (a consequence of the Eisenstein congruence
for weight-two forms of level 11), and the question's ask about `μ`-invariants.
-/

namespace OMA.S_mo_407386

/-- The number of `(x, y)` with `0 ≤ x, y < ℓ` and `y² + y + x² ≡ x³ (mod ℓ)`. -/
def pts (l : ℕ) : ℕ :=
  ((List.range l).flatMap fun x => (List.range l).map fun y => (x, y)).countP
    fun p => (p.2 * p.2 + p.2 + p.1 * p.1) % l == (p.1 * p.1 * p.1) % l

/-- `a_ℓ ≡ χ(ℓ) + ℓ χ(ℓ)⁻¹ (mod 25)` for the primes `ℓ < 60`, `ℓ ≠ 11`. -/
theorem main : ∀ l ∈ ([2, 3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59] : List ℕ),
    ∀ k < 10, 2 ^ k % 11 = l % 11 →
      ((((l : ℤ) + 1) - ((pts l : ℤ) + 1) : ℤ) : ZMod 25) =
        6 ^ k + (l : ZMod 25) * 6 ^ (4 * k) := by
  sorry

end OMA.S_mo_407386

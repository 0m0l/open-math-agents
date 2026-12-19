import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Prime.Defs

/-!
# `y² = x³ + 1` is ordinary over `𝔽_p` exactly when `p ≡ 1 (mod 3)`

Source: https://mathoverflow.net/questions/322286, question body (the question has no answer
and no comment): the asker recalls that `E : y² = x³ + 1` is ordinary (i.e. not
supersingular) if and only if `p ≡ 1 (mod 3)`.
Credit: @yhay81

Conventions. For a prime `p ≥ 5`, `E` is the curve `y² = x³ + 1` over `𝔽_p = ZMod p`, and
`N p` is the number of affine solutions `(x, y) ∈ 𝔽_p²`; with the point at infinity,
`#E(𝔽_p) = N p + 1`, so the trace of Frobenius is `a_p = p + 1 - #E(𝔽_p) = p - N p`. An
elliptic curve over `𝔽_p` is ordinary exactly when `p ∤ a_p`, i.e. here when `p ∤ N p`; this
standard criterion is how "ordinary" is expressed.

Stated here: for every prime `p ≥ 5`, `p ∤ N p` if and only if `p % 3 = 1`.

Not stated: the criterion "ordinary iff `p ∤ a_p`" itself, the question's actual ask
(ordinary curves `E₁, E₂` with `E² ≅ E₁ × E₂`), and anything over extensions of `𝔽_p`.
-/

namespace OMA.S_mo_322286

/-- The number of solutions of `y² = x³ + 1` in `𝔽_p²`. -/
noncomputable def N (p : ℕ) : ℕ := Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + 1}

/-- For a prime `p ≥ 5`, `p ∤ N p` (the curve `y² = x³ + 1` is ordinary over `𝔽_p`) exactly
when `p ≡ 1 (mod 3)`. -/
theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → (¬ p ∣ N p ↔ p % 3 = 1) := by
  sorry

end OMA.S_mo_322286

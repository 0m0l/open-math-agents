import Mathlib

/-!
# The curve `y² = x⁵ - 1` has exactly `p` affine points over `𝔽_p` when `p ≡ 2, 3 (mod 5)`

Source: https://mathoverflow.net/questions/251258, question body (no answers, no comments): the
asker considers the Jacobian `J` of the hyperelliptic curve `C : y² = x⁵ - 1` over `𝔽_p` with
`p ≡ 2, 3 (mod 5)` and states that it is a supersingular abelian surface (citing Choie, Jeong,
Lee, "Supersingular hyperelliptic curves of genus 2 over finite fields").

Stated here: the elementary point count behind that remark. For every prime `p` with
`p % 5 = 2` or `p % 5 = 3`, the affine curve `y² = x⁵ - 1` has exactly `p` points over
`ZMod p` (so `#C(𝔽_p) = p + 1` with the one point at infinity, i.e. the Frobenius trace `a₁`
over `𝔽_p` vanishes, as supersingularity requires).

Credit: @yhay81

Not stated: supersingularity of `J` itself (which also needs the count over `𝔽_{p²}`), and the
question's main problem (the Frobenius action on the Néron–Severi group).
-/

namespace OMA.S_mo_251258

theorem main : ∀ (p : ℕ) [Fact p.Prime], p % 5 = 2 ∨ p % 5 = 3 →
    Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 5 - 1} = p := by
  sorry

end OMA.S_mo_251258

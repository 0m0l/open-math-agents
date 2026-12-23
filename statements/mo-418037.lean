import Mathlib

/-!
# The exponent recurrence in a Moser iteration

Source: https://mathoverflow.net/questions/418037/would-you-help-me-to-find-this-expression

Scope: the explicit question asking whether equation (6) is correct. We use
the recurrence in (1)–(2) and immediately above (6), with the post's (r_0=2^*).
This recurrence is different from an earlier transcription in the post.
The assertion quantifies over all of the post's admissible parameters and
all positive iteration indices.
-/

namespace OMA.S_mo_418037

noncomputable def sobolevExponent (N : ℕ) : ℝ := (2 * (N : ℝ)) / ((N : ℝ) - 2)

noncomputable def moserExponent (s q : ℝ) : ℕ → ℝ
  | 0 => s
  | k + 1 => (s / 2) * (moserExponent s q k - q + 2)

noncomputable def printedExponent (s q : ℝ) (k : ℕ) : ℝ :=
  (s / 2) ^ k * s +
    (2 - q) * (s / 2) * ((1 - (s / 2) ^ (k - 1)) / (1 - s / 2))

/-- The printed value exceeds the actual exponent by exactly the omitted term. -/
theorem main :
    ∀ (N : ℕ), 2 < N →
      let s := sobolevExponent N
      ∀ (γ p q : ℝ), 1 < γ → γ + 2 < s → γ + 2 < p →
        p < (s / 2) * (γ + 2) → γ + 2 < q → q < min p s →
        ∀ (k : ℕ), 0 < k →
          printedExponent s q k - moserExponent s q k = (q - 2) * (s / 2) ^ k ∧
          moserExponent s q k < printedExponent s q k := by
  sorry

end OMA.S_mo_418037

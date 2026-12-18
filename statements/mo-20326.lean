import Mathlib

/-!
# Lacunar series with an interesting (in-formula) symmetry.

Source: https://mathoverflow.net/questions/20326
Credit: @marcusbuffett

The two displays transpose the same signed array after removing their
alternating boundary terms. The interior has bases at least two and
exponents at least one. Each display has the same boundary series
`q - q + q - ⋯`. Its Abel contribution is `q / 2`. With this
contribution the common sum tends to zero as `q` tends to zero,
which rules out the reported numerical limit of `-1 / 2`.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_20326

def term (q : ℂ) (b e : ℕ) : ℂ := (-1) ^ (b + e) * q ^ (b ^ e)

noncomputable def abelValue (q : ℂ) : ℂ :=
  q / 2 + ∑' m : ℕ, ∑' n : ℕ, term q (m + 2) (n + 1)

theorem main :
    (∀ (q : ℂ), ‖q‖ < 1 →
      Summable (fun p : ℕ × ℕ => ‖term q (p.1 + 2) (p.2 + 1)‖) ∧
        (∑' m : ℕ, ∑' n : ℕ, term q (m + 2) (n + 1)) =
          ∑' m : ℕ, ∑' n : ℕ, term q (n + 2) (m + 1)) ∧
    (∀ (q : ℂ), Tendsto (fun r : ℝ => ∑' n : ℕ, (-1 : ℂ) ^ n * q * (r : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 (q / 2))) ∧
    abelValue 0 = 0 ∧ Tendsto abelValue (𝓝 0) (𝓝 0) := by
  sorry

end OMA.S_mo_20326

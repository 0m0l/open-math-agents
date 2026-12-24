import Mathlib

/-!
# Valuation of γ - π for the Dwork Uniformizers (arXiv:2503.16881)

Source: https://arxiv.org/abs/2503.16881 (Lemma `lem:valuation.uniformizer`).
Credit: @yhay81

Lemma `lem:valuation.uniformizer` in arXiv:2503.16881 asserts that for a prime `p`, a primitive
`p`-th root of unity `ζ_p`, the Dwork uniformizer `π ∈ ℚ_p(ζ_p)` satisfying `π + π^p / p = 0`
and `π ≡ ζ_p - 1 (mod (ζ_p - 1)^2)`, and the root `γ ∈ ℚ_p(ζ_p)` satisfying
`∑_{i=0}^∞ γ^{p^i} / p^i = 0` and `γ ≡ ζ_p - 1 (mod (ζ_p - 1)^2)`, the `p`-adic valuation
(normalized so that `ord(p) = 1`) satisfies `ord(γ - π) = p - 1 + 1 / (p - 1)`.

Conventions:
* The normalized `p`-adic valuation is expressed via a non-Archimedean (`IsUltrametricDist`)
  normed field `K` of characteristic `0` with `‖(p : K)‖ = (p : ℝ)⁻¹`, so `‖x‖ = p ^ (-ord(x))`.
  Thus `ord(γ - π) = p - 1 + 1 / (p - 1)` is stated as
  `‖γ - π‖ = (p : ℝ) ^ (-((p - 1 : ℝ) + 1 / (p - 1 : ℝ)))`.
* The congruences `π ≡ ζ_p - 1` and `γ ≡ ζ_p - 1` modulo `(ζ_p - 1)^2` are stated as
  `‖π - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2` and `‖γ - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2`.
* The series equation `∑_{i=0}^∞ γ^{p^i} / p^i = 0` (note: line 482 of the paper contains a
  typo `i = 1`, while the proof on line 719 uses the true equation `i = 0`) is stated using
  `HasSum (fun i : ℕ => γ ^ (p ^ i) / (p : K) ^ i) 0`.
* Stating the lemma for any ultrametric normed field `K` of characteristic `0` with
  `‖(p : K)‖ = (p : ℝ)⁻¹` covers `ℚ_p(ζ_p)` and `ℂ_p` directly (and does not assume existence
  of `π` and `γ`, which is cited from Dwork's lemma in the paper).

Not stated here: the main theorem/conjecture on irregular Hodge-Tate comparison or the other
lemmas in the paper.
-/

namespace OMA.S_arxiv_2503_16881

/-- Lemma `lem:valuation.uniformizer` of arXiv:2503.16881:
with `ord(x) = -log_p ‖x‖`, we have `ord(γ - π) = p - 1 + 1 / (p - 1)`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K],
      ‖(p : K)‖ = (p : ℝ)⁻¹ →
      ∀ (ζ π γ : K),
        IsPrimitiveRoot ζ p →
        ‖π - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2 →
        ‖γ - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2 →
        π + π ^ p / (p : K) = 0 →
        HasSum (fun i : ℕ => γ ^ (p ^ i) / (p : K) ^ i) 0 →
        ‖γ - π‖ = (p : ℝ) ^ (-((p - 1 : ℝ) + 1 / (p - 1 : ℝ))) := by
  sorry

end OMA.S_arxiv_2503_16881

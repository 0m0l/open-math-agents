import Mathlib

/-!
# Dilogarithm limit formula claimed for ∑_{r ≥ 2} ζ(r) / r²

Source: https://mathoverflow.net/questions/378665 (Update in the question body)
Credit: @yhay81

Claim (from the Update in the question body): The author states that the series
∑_{r ≥ 2} ζ(r) / r² can be transformed to
  lim_{n → ∞} (H_n - γ - ∑_{k=1}^n Li_2(1/k)),
where H_n is the n-th harmonic number, γ is the Euler-Mascheroni constant, and Li_2 is the
dilogarithm.

Conventions:
- `li2 x` is the standard dilogarithm series `∑_{r ≥ 1} x^r / r²`.
- `H_n` is Mathlib's `harmonic n` cast to `ℝ`.
- `γ` is Mathlib's `Real.eulerMascheroniConstant`.
- `ζ(r)` for integer `r ≥ 2` is `(riemannZeta (r : ℂ)).re`.
- The limit equality is formalized as `Filter.Tendsto` to the value of the series (avoiding
  `limUnder` ambiguity).
- Note: this claimed identity is false because `Li_2(1/k) ≥ 1/k` for every `k ≥ 1`, so
  `H_n - γ - ∑_{k=1}^n Li_2(1/k) ≤ -γ < -1/2` for all `n`, whereas `∑_{r ≥ 2} ζ(r) / r² ≥ 0`
  (in fact the correct sign rearrangement is `∑_{k=1}^n Li_2(1/k) - H_n → ∑_{r ≥ 2} ζ(r) / r²`).

Not stated here: the open-ended question of whether ∑_{r ≥ 2} ζ(r) / r² has a closed form, and the
intermediate digamma integral expression.
-/

namespace OMA.S_mo_378665

/-- The dilogarithm power series `Li_2(x) = ∑_{r ≥ 1} x^r / r²`. -/
noncomputable def li2 (x : ℝ) : ℝ :=
  ∑' r : ℕ, x ^ (r + 1) / ((r + 1 : ℝ) ^ 2)

theorem main :
    Filter.Tendsto
      (fun n : ℕ =>
        (harmonic n : ℝ) - Real.eulerMascheroniConstant -
          ∑ k ∈ Finset.Icc 1 n, li2 (1 / (k : ℝ)))
      Filter.atTop
      (nhds (∑' r : ℕ, (riemannZeta (r + 2 : ℂ)).re / ((r + 2 : ℝ) ^ 2))) := by
  sorry

end OMA.S_mo_378665

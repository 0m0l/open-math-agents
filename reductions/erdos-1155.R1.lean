import OMAStatements.S_erdos_1155

/-!
Erdős Problem 1155 asks whether `𝔼 f(n) ≍ n^{3/2}` for the random triangle-removal process.
The two-sided bound splits into an independent lower bound `𝔼 f(n) ≫ n^{3/2}` and upper bound
`𝔼 f(n) ≪ n^{3/2}`, each with its own constant.  (Known: Bohman–Frieze–Lubetzky give
`f(n) = n^{3/2+o(1)}` almost surely; neither bound on the expectation with exponent exactly
`3/2` follows.)
-/

-- Reduction erdos-1155.R1 of Erdős Problem 1155
-- Credit: @jdenwood
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_erdos_1155_R1

open Filter OMA.S_erdos_1155

/-- Lower bound: the expected number of edges left by the triangle-removal process on `K_n` is
at least `c n^{3/2}` for some `c > 0` and all large `n`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (expectedF n : ℝ)

/-- Upper bound: the expected number of edges left by the triangle-removal process on `K_n` is
at most `C n^{3/2}` for some `C > 0` and all large `n`. -/
def H2 : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (expectedF n : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1155.main := by
  rintro ⟨c, hc, h1⟩ ⟨C, hC, h2⟩
  exact ⟨c, hc, C, hC, h1.and h2⟩

end OMA.R_erdos_1155_R1

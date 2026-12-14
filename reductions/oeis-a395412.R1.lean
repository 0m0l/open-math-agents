import OMAStatements.S_oeis_a395412

/-!
# Reduction of OEIS A395412

Splits the conjunction into the pointwise nonvanishing conjecture and the asymptotic limit.
-/

namespace OMA.R_oeis_a395412_R1

open OMA.S_oeis_a395412

/-- Every term `a n` for `n ≥ 1` is nonzero. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n ≠ 0

/-- The normalized partial sums converge to `6 * exp(γ) / π^2`. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) /
      (∑ n ∈ Finset.Icc 1 N, Real.log (pr n : ℝ)))
    Filter.atTop
    (nhds (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395412.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a395412_R1

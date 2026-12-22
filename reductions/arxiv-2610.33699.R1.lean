import OMAStatements.S_arxiv_2610_33699
import Mathlib

/-!
# Reduction to the sign of a fractional Laplace density

Source: https://arxiv.org/abs/2610.33699, equations (2.1), (3.7), (3.9), (3.10).
Credit: @SaveEnergy

For 0 < α < 1 and n ≥ 2 the density from Proposition 3.2 differs from the
series below by the positive factor 2 d! p / Γ(1-α), with p = 2n+m-1 and
d = p-1. Thus the series retains its sign. The paper's strict bounds place
the fractional excess in (0,1), and the admissible exponents form an interval
(Lemma 2.1). These results give the first step. The second asks for asymptotic
control of thresholds computed entirely from the explicit integral series.
-/

namespace OMA.R_arxiv_2610_33699_R1

open Filter OMA.S_arxiv_2610_33699

/-- Identify the fractional excess by testing the density on the positive axis. -/
def H1 : Prop :=
  let caputo : ℕ → ℝ → ℝ → ℝ := fun p α s =>
    ∫ u in (0 : ℝ)..s, (s - u) ^ (-α) *
      ((1 + u ^ 2) ^ (-((p : ℝ) + 1) / 2) * Real.sin (((p : ℝ) + 1) * Real.arctan u))
  let threshold : ℕ → ℕ → ℝ := fun n m =>
    sSup {α ∈ Set.Ioo (0 : ℝ) 1 | ∀ t : ℝ, 0 < t →
      0 ≤ ∑' k : ℕ, let a := 2 * Real.pi * ((k : ℝ) + 1)
        a ^ (-(2 * (n : ℝ)) - α) * caputo (2 * n + m - 1) α (t / a)}
  ∀ n m : ℕ, 2 ≤ n → fractionalExcess n m = threshold n m

/-- The scaled density thresholds are Cauchy for each fixed derivative order. -/
def H2 : Prop :=
  let caputo : ℕ → ℝ → ℝ → ℝ := fun p α s =>
    ∫ u in (0 : ℝ)..s, (s - u) ^ (-α) *
      ((1 + u ^ 2) ^ (-((p : ℝ) + 1) / 2) * Real.sin (((p : ℝ) + 1) * Real.arctan u))
  let threshold : ℕ → ℕ → ℝ := fun n m =>
    sSup {α ∈ Set.Ioo (0 : ℝ) 1 | ∀ t : ℝ, 0 < t →
      0 ≤ ∑' k : ℕ, let a := 2 * Real.pi * ((k : ℝ) + 1)
        a ^ (-(2 * (n : ℝ)) - α) * caputo (2 * n + m - 1) α (t / a)}
  ∀ m : ℕ, CauchySeq (fun n : ℕ => (2 * (n : ℝ) - 1) * threshold n m)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_33699.main := by
  intro hsign hcauchy m
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy m)
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [hsign n m hn]

end OMA.R_arxiv_2610_33699_R1

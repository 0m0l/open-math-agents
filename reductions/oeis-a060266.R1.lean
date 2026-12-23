import OMAStatements.S_oeis_a060266

-- Reduction oeis-a060266.R1 of A060266: Difference between 2n and the following prime.
-- Credit: @jwiedeman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 carries the open prime-gap content (equivalent to Heath-Brown's second-moment conjecture
-- sum_{p_n <= x} (p_{n+1} - p_n)^2 ~ 2 x log x); H2 is the elementary normalisation
-- sum_{k <= n} log(2k) ~ n log n (Stirling-type bounds on log n!).

namespace OMA.R_oeis_a060266_R1

open Filter Topology

/-- The partial sums of A060266 grow like `n log n`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (∑ k ∈ Finset.Icc 1 n, (OMA.S_oeis_a060266.a k : ℝ)) / ((n : ℝ) * Real.log n)) atTop (𝓝 1)

/-- `∑_{k=1}^n log (2k) ∼ n log n`. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    (∑ k ∈ Finset.Icc 1 n, Real.log (2 * (k : ℝ))) / ((n : ℝ) * Real.log n)) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060266.main := by
  intro h1 h2
  have h := h1.div h2 one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hne : (n : ℝ) * Real.log n ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ hne _ _

end OMA.R_oeis_a060266_R1

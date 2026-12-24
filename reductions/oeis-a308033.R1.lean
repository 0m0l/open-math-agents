import OMAStatements.S_oeis_a308033

-- Reduction oeis-a308033.R1 of A308033: Lagarias's inequality sigma(k) <= H_k + exp(H_k) log(H_k).
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lagarias's inequality from Robin's inequality

Lagarias (2002) showed that `σ(k) ≤ H_k + exp(H_k) log(H_k)` for all `k ≥ 1` is equivalent to the
Riemann hypothesis. His proof goes through Robin's criterion; this file records that route.

* `H1` is the open core, Robin's inequality: `σ(k) < e^γ k log log k` for `k ≥ 5041`
  (Robin 1984: equivalent to the Riemann hypothesis).
* `H2` is a known analytic lemma (Lagarias, Lemma 3.1): `e^γ k log log k ≤ exp(H_k) log(H_k)`,
  which follows from `H_k > log k + γ`.
* `H3` is a finite check: the inequality for `1 ≤ k ≤ 5040`.

`main` chains `H1` and `H2` for `k ≥ 5041` and drops the nonnegative term `H_k`.
-/

namespace OMA.R_oeis_a308033_R1

open OMA.S_oeis_a308033

/-- Open core: Robin's inequality (equivalent to the Riemann hypothesis). -/
def H1 : Prop := ∀ k : ℕ, 5041 ≤ k →
  (∑ d ∈ k.divisors, (d : ℝ)) < Real.exp Real.eulerMascheroniConstant * k * Real.log (Real.log k)

/-- Known: Lagarias's comparison of `e^γ k log log k` with `exp(H_k) log(H_k)`. -/
def H2 : Prop := ∀ k : ℕ, 5041 ≤ k →
  Real.exp Real.eulerMascheroniConstant * k * Real.log (Real.log k) ≤
    Real.exp ((harmonicCyclic k : ℝ)) * Real.log ((harmonicCyclic k : ℝ))

/-- Finite check: the inequality for `1 ≤ k ≤ 5040`. -/
def H3 : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ 5040 →
  (∑ d ∈ k.divisors, (d : ℝ)) ≤ (harmonicCyclic k : ℝ) + Real.exp ((harmonicCyclic k : ℝ)) * Real.log ((harmonicCyclic k : ℝ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a308033.main := by
  intro h1 h2 h3 k hk
  rcases Nat.lt_or_ge k 5041 with h | h
  · exact h3 k hk (by omega)
  · have hH : (0 : ℝ) ≤ (harmonicCyclic k : ℝ) := by
      unfold harmonicCyclic
      exact_mod_cast Finset.sum_nonneg (fun i _ => by positivity)
    linarith [h1 k h, h2 k h]

end OMA.R_oeis_a308033_R1

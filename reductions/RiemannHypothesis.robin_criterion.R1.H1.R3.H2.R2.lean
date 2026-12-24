import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R3
import Mathlib

-- Reduction RiemannHypothesis.robin_criterion.R1.H1.R3.H2.R2 of step RiemannHypothesis.robin_criterion.R1.H1.R3.H2
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8b215cf4eaf8776a79fc1a62eb0fcb7d18780a3e/reductions/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.lean (via LTS Wiki)
-- The three hypotheses and the last step of the argument are those of that file (its H2, H3, H4 and large_bound).

/-!
# Robin's inequality for log n ≥ 74500 under the Riemann hypothesis, in three independent parts

This follows the public Lean proof Robin1984 (https://github.com/kimihiro64/Robin1984, Apache-2.0, theorem
`nativeRobinInequality_of_RH_large_log`), after G. Robin (1984). In one file that proof is above the size limit, so it is
split where the Riemann hypothesis enters.

* `H1` is unconditional: the exact partial summation for the sum of 1/p over the primes up to x, with the
  Meissel-Mertens constant and a one-sided bound for the Euler correction.
* `H2` is the only part that uses the Riemann hypothesis: the expansion of the logarithmic derivative of zeta over its
  zeros on the critical line, counted with multiplicity, together with the first moments of the zeros.
* `H3` is the comparison. From the data of `H1` and `H2` it derives, for H = log n ≥ 74500 and the budget
  b = (113/50) / (√H log H), that the excess of log (σ(n)/n) over γ + log log log n is below b minus the cost of the
  prime squares, and that this cost is at least b.

Hence the excess is negative, which is Robin's inequality for n.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3_H2_R2

open Real Finset
open scoped ArithmeticFunction.sigma
open MeasureTheory Set

/-- Exact partial summation for the reciprocals of the primes, with a one-sided Euler correction. -/
def H1 : Prop :=
  ∃ M : ℝ, (∀ S : Finset ℕ, M - eulerMascheroniConstant ≤
        ∑ p ∈ S, if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
      ∀ x : ℝ, 2 ≤ x →
        IntegrableOn (fun t : ℝ => (Chebyshev.theta t - t) *
          ((1 / log t + 1 / (log t)^2) / t^2)) (Ioi x) ∧
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) =
          log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
            ∫ t in Ioi x, (Chebyshev.theta t - t) * ((1 / log t + 1 / (log t)^2) / t^2)

/-- The critical-line expansion under the Riemann hypothesis, with zeros indexed with their multiplicities. -/
def H2 : Prop :=
  RiemannHypothesis → ∃ (ι : Type) (ρ : ι → ℂ) (c : ℂ),
    (∀ p, ρ p ≠ 0) ∧ (∀ p, (ρ p).re = 1/2) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (3/2 : ℝ)) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (2 : ℕ)) ∧
    (∑' p, (‖ρ p‖⁻¹) ^ (2 : ℕ)) = eulerMascheroniConstant + 2 - log (4 * π) ∧
    (-2 : ℂ) * c = (eulerMascheroniConstant : ℂ) + 2 - (log (4 * π) : ℂ) ∧
    ∀ s : ℂ, 1 < s.re → -deriv riemannZeta s / riemannZeta s =
      -c - (∑' p, (1 / (s - ρ p) + 1 / ρ p)) +
      1 / (s - 1) - (1/2 : ℂ) * log π + (1/2 : ℂ) * Complex.digamma (s / 2 + 1)

/-- The weighted explicit formula and the arithmetic cost comparison. -/
def H3 : Prop :=
  (∃ M : ℝ, (∀ S : Finset ℕ, M - eulerMascheroniConstant ≤
        ∑ p ∈ S, if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
      ∀ x : ℝ, 2 ≤ x →
        IntegrableOn (fun t : ℝ => (Chebyshev.theta t - t) *
          ((1 / log t + 1 / (log t)^2) / t^2)) (Ioi x) ∧
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) =
          log (log x) + M + (Chebyshev.theta x - x) / (x * log x) -
            ∫ t in Ioi x, (Chebyshev.theta t - t) * ((1 / log t + 1 / (log t)^2) / t^2)) →
  (∃ (ι : Type) (ρ : ι → ℂ) (c : ℂ),
    (∀ p, ρ p ≠ 0) ∧ (∀ p, (ρ p).re = 1/2) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (3/2 : ℝ)) ∧
    Summable (fun p => (‖ρ p‖⁻¹) ^ (2 : ℕ)) ∧
    (∑' p, (‖ρ p‖⁻¹) ^ (2 : ℕ)) = eulerMascheroniConstant + 2 - log (4 * π) ∧
    (-2 : ℂ) * c = (eulerMascheroniConstant : ℂ) + 2 - (log (4 * π) : ℂ) ∧
    ∀ s : ℂ, 1 < s.re → -deriv riemannZeta s / riemannZeta s =
      -c - (∑' p, (1 / (s - ρ p) + 1 / ρ p)) +
      1 / (s - 1) - (1/2 : ℂ) * log π + (1/2 : ℂ) * Complex.digamma (s / 2 + 1)) →
  ∀ n : ℕ, 74500 ≤ log n →
    let H := log n
    let b := 113 / 50 * (H^(-(1/2 : ℝ)) * (log H)⁻¹)
    let cost := ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (log p / (H * log H)) (((p : ℝ)⁻¹)^2)
    log ((σ 1 n : ℝ) / n) - eulerMascheroniConstant - log (log H) < b - cost ∧ b ≤ cost

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3.H2 := by
  intro primes expansion comparison hRH n hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hσ : 0 < (σ 1 n : ℝ) := by
    have hpos : 0 < σ 1 n := by
      rw [ArithmeticFunction.sigma_apply]
      exact Finset.sum_pos (fun i hi => pow_pos (Nat.pos_of_mem_divisors hi) _)
        ⟨1, Nat.one_mem_divisors.mpr hn0⟩
    exact_mod_cast hpos
  have hlog : 0 < log (log n) := log_pos (by linarith)
  obtain ⟨hUpper,hLower⟩ := comparison primes (expansion hRH) n hn
  have hlt : log ((σ 1 n : ℝ) / n) < eulerMascheroniConstant + log (log (log n)) := by
    exact sub_lt_iff_lt_add'.mp (sub_lt_iff_lt_add.mp
      (lt_of_lt_of_le hUpper (sub_nonpos.mpr hLower)) |>.trans_eq (zero_add _))
  rw [mul_right_comm, ← div_lt_iff₀ hn']
  apply (log_lt_log_iff (div_pos hσ hn') (mul_pos (exp_pos _) hlog)).mp
  rwa [log_mul (exp_pos _).ne' hlog.ne', log_exp]

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3_H2_R2

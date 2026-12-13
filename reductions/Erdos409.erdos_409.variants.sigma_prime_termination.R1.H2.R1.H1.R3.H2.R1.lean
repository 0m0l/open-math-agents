-- Reused from proofs/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H1.lean and
-- reductions/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R3.lean:
-- `step`, `step_eq`, and the block/offset kernel-table method.
import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R3

-- Reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R3.H2.R1 of step
--   Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R3.H2
-- Credit: @bigfish170
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős Problem 409 (σ-prime termination), odd inputs: the window `400 < n ≤ 500`

Step `R3.H2` is `∀ odd n > 400, the orbit of n under m ↦ σ(m) - 1 reaches a prime`.
This file splits that statement at `n = 500`:

* `H1` is the window `400 < n ≤ 500` restricted to odd `n`, i.e. the 50 inputs
  `401, 403, …, 499`, and it is proved here outright: `block` checks those 50 odd inputs with
  `decide +kernel` (no `native_decide`, no axiom) and `finite` assembles `H1` from it. Every
  one of them reaches a prime within 11 iterates, and the largest value met on any of the 50
  orbits is below `7000`, so every `σ` the kernel evaluates is the divisor sum of a small
  number.
* `H2` is the remaining tail: odd `n > 500`.

So `H1 ∧ H2` is exactly the step `R3.H2`, and this file narrows the open range of the odd side
from `400 < n` to `500 < n`. The point of the file is the verified window: it is a genuinely
weaker statement than the step, not a restatement of it.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R3_H2_R1

open scoped BigOperators

/-- `σ(n) - 1`, computed from the factorization formula (kernel-evaluable). -/
private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = fun n => ArithmeticFunction.sigma 1 n - 1 := by
  funext n
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

/-- The verified window `400 < n ≤ 500`, odd `n`. -/
def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 500 → Odd n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- The remaining tail: odd `n > 500`. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → Odd n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Each of the 50 odd inputs `401, 403, …, 499` reaches a prime within 11 iterates. -/
private theorem block (b : Fin 50) : ∃ i : Fin 12, (step^[i.val] (401 + 2 * b.val)).Prime := by
  fin_cases b <;> decide +kernel

/-- The window, proved outright. -/
theorem finite : H1 := by
  intro n hn hN hodd
  rw [Nat.odd_iff] at hodd
  have hb : (n - 401) / 2 < 50 := by omega
  have heq : 401 + 2 * ((n - 401) / 2) = n := by omega
  obtain ⟨i, hi⟩ := block ⟨(n - 401) / 2, hb⟩
  rw [heq] at hi
  exact ⟨i.val, by simpa only [step_eq] using hi⟩

/-- The two ranges cover every odd `n > 400`, giving the step. -/
theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 n hn hodd
  by_cases h : n ≤ 500
  · exact h1 n hn h hodd
  · exact h2 n (by omega) hodd

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R3_H2_R1

import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R2

-- Credit: @MBimrose
-- Reuses the prime-factorisation form of the divisor sum and the kernel-table pattern of the merged
-- same-problem step proofs/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H1.lean
-- (Apache-2.0, google-deepmind/formal-conjectures); the class table below is new.

/-!
# Erdős 409: the `23 mod 24` orbit class splits at `n = 1991`

Reduction of the step `Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R2.H1`
(the invariant class `n ≡ 23 (mod 24)` of the divisor-sum iteration `m ↦ σ₁(m) − 1`).

* `H1` — **proved in this file by a kernel computation** (`decide +kernel`): every class member
  `300 < n ≤ 1991` has a prime in its orbit, with at most 9 iteration steps.
* `H2` — the honest residual: the same statement above `1991`, i.e. the open tail of the branch.
  (erdosproblems.com/409 carries no proof claim for the σ-iteration; the class is verified
  computationally to `10^7` by an exhaustive exact-arithmetic scan, which is evidence, not a proof.)

The orbit is `f^[k] n` with `f m = σ₁ m - 1`; `f` maps the class into itself and strictly increases
while the value is composite, so "reaches a prime" is equivalent to "does not stay composite
forever". The kernel table is computed with the prime-factorisation formula for `σ₁`, exactly as the
merged step `...R1.H1` does for `n ≤ 300`.
-/

open scoped ArithmeticFunction.sigma

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R2_H1_R1

/-- The class statement on a bounded range (proved below by kernel computation). -/
def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 1991 → n % 24 = 23 →
  ∃ i, ((fun m : ℕ => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- The open tail of the same class statement. -/
def H2 : Prop := ∀ n : ℕ, 1991 < n → n % 24 = 23 → ¬ n.Prime →
  ¬ (ArithmeticFunction.sigma 1 n - 1).Prime →
  (∃ b : ℕ, 300 < b ∧ b < n ∧ b % 24 = 23 ∧ ArithmeticFunction.sigma 1 b = n + 1) →
  ∃ i, ((fun m : ℕ => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

namespace Aux

private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq (n : ℕ) : step n = ArithmeticFunction.sigma 1 n - 1 := by
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

private theorem iterate_eq (k n : ℕ) :
    ((fun m : ℕ => ArithmeticFunction.sigma 1 m - 1)^[k] n) = (step^[k] n) := by
  rw [show (fun m : ℕ => ArithmeticFunction.sigma 1 m - 1) = step from by
    funext m
    exact (step_eq m).symm]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
/-- Kernel table: the class `23 mod 24` on `311 … 1991` (`n = 23 + 24*(12+j)`), ≤ 9 steps. -/
private theorem table (j : Fin 71) : ∃ i : Fin 10,
    (step^[i.val] (23 + 24 * (12 + j.val))).Prime := by
  fin_cases j <;> decide +kernel

end Aux

/-- `H1` holds: kernel-verified on the whole bounded range. -/
theorem h1_proof : H1 := by
  intro n hn hN hmod
  set q := n / 24 with hq
  have hnq : n = 24 * q + 23 := by
    have h := Nat.div_add_mod n 24
    rw [hmod, ← hq] at h
    omega
  obtain ⟨i, hi⟩ := Aux.table ⟨q - 12, by omega⟩
  refine ⟨i.val, ?_⟩
  rw [Aux.iterate_eq]
  have hz : 23 + 24 * (12 + (q - 12)) = n := by omega
  rwa [hz] at hi

theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R2.H1 := by
  intro h1 h2 n hn hmod hnp hstep hpred
  by_cases hN : n ≤ 1991
  · exact h1 n hn hN hmod
  · exact h2 n (by omega) hmod hnp hstep hpred

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R2_H1_R1

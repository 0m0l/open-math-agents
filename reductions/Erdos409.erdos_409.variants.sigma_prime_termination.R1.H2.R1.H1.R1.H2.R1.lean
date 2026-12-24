import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1

-- Reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1.H2.R1 of step
--   Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1.H2
-- (the odd SQUARE tail `n > 512` of the merged odd-tail split).
-- Credit: @MBimrose
-- Reuses, with credit, the `step`/`step_eq` kernel-evaluation pattern and the window method of the
-- merged same-problem reductions
--   reductions/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.lean and
--   reductions/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H1.R1.lean

/-!
# Erdős 409 (σ-prime termination): the first kernel-checked window of the odd SQUARE tail

The step asks: every odd square `n > 512` reaches a prime under `m ↦ σ m - 1`. Squares are sparse,
so a short interval covers few of them: `512 < n ≤ 640` contains exactly two, `529 = 23^2`
and `625 = 25^2`.

This file proves that window outright in the Lean kernel (`decide +kernel`, never
`native_decide`) and leaves the rest as the strictly narrower residual `H2`:

* `H1` — the window `512 < n ≤ 640` for odd squares (proved below, `window`);
* `H2` — the open tail `n > 640` for odd squares;
* `main` — `H1 → H2 →` the parent step.

Both orbits reach a prime in two iterates (endpoints `1439` and `2351`), so no orbit here
exceeds `2351`.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1

/-- The window `512 < n ≤ 640` of the odd square tail, proved below. -/
def H1 : Prop := ∀ n : ℕ, 512 < n → n ≤ 640 → Odd n → IsSquare n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- The open odd square tail `n > 640`. -/
def H2 : Prop := ∀ n : ℕ, 640 < n → Odd n → IsSquare n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- `σ n - 1`, evaluated from the factorization formula so that the kernel never unfolds the
noncomputable divisor set. Reused from the merged reductions of this problem. -/
private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = fun n => ArithmeticFunction.sigma 1 n - 1 := by
  funext n
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- The odd squares `512 < k^2 ≤ 640`, i.e. `k = 23, 25`, reach a prime in at most two iterates. -/
private theorem table (i : Fin 2) :
    ∃ j : Fin 3, (step^[j.val] ((23 + 2 * i.val) ^ 2)).Prime := by
  fin_cases i <;> decide +kernel

/-- The window: odd squares `512 < n ≤ 640` reach a prime. -/
theorem window : H1 := by
  intro n h512 h640 hodd hsq
  obtain ⟨k, hk⟩ := hsq.exists_sq
  have hko : Odd k := by
    rcases Nat.even_or_odd k with he | ho
    · exfalso
      obtain ⟨r, hr⟩ := he
      have h2 : Even (k ^ 2) := ⟨2 * (r * r), by rw [hr]; ring⟩
      rw [hk] at hodd
      exact (Nat.not_odd_iff_even.mpr h2) hodd
    · exact ho
  obtain ⟨u, hu⟩ := hko
  have hk23 : 23 ≤ k := by
    by_contra! h
    have hle : k ≤ 22 := by omega
    have hle' : k ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← hk] at hle'
    omega
  have hk25 : k ≤ 25 := by
    by_contra! h
    have hge : 26 ≤ k := by omega
    have hge' : 26 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← hk] at hge'
    omega
  obtain ⟨j, hp⟩ := table ⟨(k - 23) / 2, by omega⟩
  refine ⟨j.val, ?_⟩
  rw [step_eq] at hp
  have hidx : 23 + 2 * ((k - 23) / 2) = k := by omega
  rw [hidx, ← hk] at hp
  exact hp

theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn hodd hsq
  by_cases h640 : n ≤ 640
  · exact h1 n hn h640 hodd hsq
  · exact h2 n (by omega) hodd hsq

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H1_R1_H2_R1

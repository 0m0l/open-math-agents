import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H2.R2 of step
--   Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H2
-- Credit: lead sw-16q.11.2
-- Builds on reductions/Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.lean
-- (whose `H2` is the even class with square odd part) and reuses, with citation, the
-- `square_part` argument of
-- reductions/Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.lean
-- that turns that class into `n = m^2` or `n = 2*m^2`.

/-!
# The verified even window `300 < n ≤ 512` of the σ-orbit problem

The parent step `R1.H2.R1.H2` asks that every even `n > 300` all of whose odd prime exponents are
even reach a prime under `m ↦ σ(m) - 1`.

This file proves the window `300 < n ≤ 512` outright. Such an `n` is `m^2` or `2*m^2`; in the
window the parameters are `18 ≤ m ≤ 22` even (3 values) and `13 ≤ m ≤ 16` (4 values), and for each of the 7 values a kernel computation exhibits the orbit reaching a prime in at most 9 iterations. The tail `n > 512` is left as two strictly weaker
statements, split by the same two shapes.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2

open Finset

private def step (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) - 1

private theorem step_eq : step = fun n => ArithmeticFunction.sigma 1 n - 1 := by
  funext n
  by_cases h : n = 0
  · simp [h, step]
  · rw [step, if_neg h, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h]

/-- `square_part`, reused from the sibling reduction: an even `n` whose odd prime exponents are all
even is a square or twice a square. -/
private theorem square_part {n : ℕ} (hn : 1 < n) (heven : Even n)
    (h : ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) :
    ∃ m : ℕ, n = m ^ 2 ∨ n = 2 * m ^ 2 := by
  let S := n.primeFactors
  let a := n.factorization
  let m := ∏ p ∈ S, p ^ (a p / 2)
  refine ⟨m, ?_⟩
  have hf : (∏ p ∈ S, p ^ (a p)) = n := by
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have hm : m ^ 2 = ∏ p ∈ S, p ^ (a p / 2 * 2) := by
    dsimp only [m]
    rw [← prod_pow]
    simp only [pow_mul]
  have h2 : 2 ∈ S := Nat.prime_two.mem_primeFactors heven.two_dvd (by omega)
  have heq (p : ℕ) (hp : p ∈ S) (hne : p ≠ 2) : p ^ (a p) = p ^ (a p / 2 * 2) := by
    obtain ⟨x, hx⟩ := h p hp hne
    have : a p = x + x := hx
    congr 1
    omega
  by_cases he : Even (a 2)
  · left
    rw [← hf, hm]
    apply prod_congr rfl
    intro p hp
    by_cases hp2 : p = 2
    · subst p
      obtain ⟨x, hx⟩ := he
      congr 1
      omega
    · exact heq p hp hp2
  · right
    have hd : a 2 = a 2 / 2 * 2 + 1 := by
      obtain ⟨x, hx⟩ := Nat.not_even_iff_odd.mp he
      omega
    have hrem : (∏ p ∈ S.erase 2, p ^ (a p)) = ∏ p ∈ S.erase 2, p ^ (a p / 2 * 2) :=
      prod_congr rfl (fun p hp => heq p (mem_erase.mp hp).2 (mem_erase.mp hp).1)
    rw [← hf, hm, ← mul_prod_erase S (fun p => p ^ (a p)) h2,
      ← mul_prod_erase S (fun p => p ^ (a p / 2 * 2)) h2, hrem]
    conv_lhs => rw [hd, pow_succ]
    ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tableSq (i : Fin 3) :
    ∃ j : Fin 10, (step^[j.val] ((18 + 2 * i.val) ^ 2)).Prime := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tableTwice (i : Fin 4) :
    ∃ j : Fin 10, (step^[j.val] (2 * (13 + i.val) ^ 2)).Prime := by
  fin_cases i <;> decide +kernel

/-- The window `300 < n ≤ 512` of the even class reaches a prime in at most 9 steps. -/
private theorem window (n : ℕ) (h300 : 300 < n) (h512 : n ≤ 512) (heven : Even n)
    (hclass : ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) :
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime := by
  obtain ⟨m, hm | hm⟩ := square_part (by omega) heven hclass
  · subst hm
    have hmeven : Even m := by
      have h : Even (m * m) := by simpa [pow_two] using heven
      exact (Nat.even_mul.mp h).elim id id
    have hm18 : 18 ≤ m := by nlinarith
    have hm22 : m ≤ 22 := by nlinarith
    obtain ⟨t, rfl⟩ := hmeven
    have ht : 9 ≤ t := by omega
    have ht2 : t < 12 := by omega
    obtain ⟨j, hp⟩ := tableSq ⟨t - 9, by omega⟩
    have hidx : 18 + 2 * (t - 9) = t + t := by omega
    rw [hidx] at hp
    rw [step_eq] at hp
    exact ⟨j.val, hp⟩
  · subst hm
    have hm13 : 13 ≤ m := by nlinarith
    have hm16 : m ≤ 16 := by nlinarith
    obtain ⟨j, hp⟩ := tableTwice ⟨m - 13, by omega⟩
    have hidx : 13 + (m - 13) = m := by omega
    rw [hidx] at hp
    rw [step_eq] at hp
    exact ⟨j.val, hp⟩

/-- The open tail on even squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 512 < n → Even n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) →
    (∃ m : ℕ, n = m ^ 2) →
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- The open tail on twice a square. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 < n → Even n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) →
    (∃ m : ℕ, n = 2 * m ^ 2) →
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1.H2 := by
  intro hsq htwice n hn heven hclass
  by_cases h512 : n ≤ 512
  · exact window n hn h512 heven hclass
  · obtain ⟨m, hm | hm⟩ := square_part (by omega) heven hclass
    · exact hsq n (by omega) heven hclass ⟨m, hm⟩
    · exact htwice n (by omega) heven hclass ⟨m, hm⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2

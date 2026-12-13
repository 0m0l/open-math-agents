import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1_H2_R1

/-! Kernel certificates for the prime count and primorial at 2^16. -/
namespace PrimeBlock
open Nat Finset

-- Every composite in the table has a prime divisor at most 256.
private def test (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n.gcd (min 256 (n - 1)).factorial == 1)

private theorem correct (n : ℕ) (hn : n ≤ 65536) : test n = true ↔ n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h, hg⟩
    have hh := (coprime_factorial_iff (m := n) (n := min 256 (n-1)) (by omega)).mp hg
    by_contra np
    have hs := minFac_sq_le_self (by omega) np
    have hl := (not_prime_iff_minFac_lt h).mp np
    have : n.minFac ≤ 256 := by
      by_contra! hi
      nlinarith
    omega
  · intro hp
    exact ⟨hp.two_le, hp.coprime_factorial_of_lt (show min 256 (n-1) < n by
      have := hp.two_le
      omega)⟩

-- Balanced recursion keeps the kernel evaluation stack shallow.
private def block (op : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f (a+1)
  | k+1, a => op (block op f k a) (block op f k (a + 2^k))

private theorem fold (op : ℕ → ℕ → ℕ) (f g : ℕ → ℕ)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (step : ∀ a, a+1 ≤ 65536 → g (a+1) = op (g a) (f (a+1)))
    (k a : ℕ) (h : a + 2^k ≤ 65536) :
    g (a + 2^k) = op (g a) (block op f k a) := by
  induction k generalizing a with
  | zero => exact step a h
  | succ k ih =>
    rw [pow_succ, mul_two, ← Nat.add_assoc] at h ⊢
    rw [ih _ h, ih a ((Nat.le_add_right _ _).trans h), assoc, block]

private def count (n : ℕ) := if test n then 1 else 0
private def factor (n : ℕ) := if test n then n else 1

set_option maxHeartbeats 8000000 in
private theorem size : block (· + ·) count 16 0 ≤ 6542 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem lower : 2 ^ 94000 ≤ block (· * ·) factor 16 0 := by decide +kernel

private theorem bounds (k : ℕ) (hk : 0 + 2^k ≤ 65536)
    (hc : block (· + ·) count k 0 ≤ 6542) (hp : 2^94000 ≤ block (· * ·) factor k 0) :
    primeCounting (0 + 2^k) ≤ 6542 ∧ 2 ^ 94000 ≤ primorial (0 + 2^k) := by
  have c := fold (· + ·) count (fun n => (primesLE n).card) Nat.add_assoc
    (by
      intro a ha
      simp only [count, correct _ ha, primesLE_succ]
      split <;> simp [notMem_primesLE]) k 0 hk
  have p := fold (· * ·) factor primorial Nat.mul_assoc
    (by
      intro a ha
      simp only [factor, correct _ ha, primorial_eq_prod_primesLE, primesLE_succ]
      split <;> simp [notMem_primesLE, mul_comm]) k 0 hk
  rw [primesLE_zero, card_empty, zero_add (block (· + ·) count k 0)] at c
  rw [primorial_zero, one_mul] at p
  rw [← primesLE_card_eq_primeCounting, c, p]
  exact ⟨hc, hp⟩

end PrimeBlock

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1.H2
  rw [show (65536 : ℕ) = 0 + 2^16 by decide]
  exact PrimeBlock.bounds 16 (by decide) PrimeBlock.size PrimeBlock.lower

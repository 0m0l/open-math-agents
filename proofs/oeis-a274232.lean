import OMAStatements.S_oeis_a274232

/-!
Adding two to each of three (possibly zero) parts increases their sum by six.
Only the partitions with smallest part zero or one are left over.
This follows the earlier formal proofs by Genbox, colorcatalyst, and stefancoburn
of the OEIS conjectures formalized by ivillar.
-/

open Finset OMA.S_oeis_a274232

private def f (N : ℕ) := ∑ c ∈ range (N / 3 + 1), ((N - c) / 2 + 1 - c)

private lemma step (N : ℕ) : f (N + 6) = f N + N + 6 := by
  unfold f
  rw [show (N + 6) / 3 + 1 = N / 3 + 1 + 2 by omega, sum_range_succ', sum_range_succ',
    sum_congr rfl fun c hc => show (N + 6 - (c + 1 + 1)) / 2 + 1 - (c + 1 + 1) =
      (N - c) / 2 + 1 - c by simp at hc; omega]
  omega

private lemma formula (q r : ℕ) (hr : r = 2 ∨ r = 4) :
    12 * f (6 * q + r) = (6 * q + r) ^ 2 + 6 * (6 * q + r) + 8 := by
  induction q with
  | zero => rcases hr with rfl | rfl <;> decide
  | succ q ih =>
    rw [show 6 * (q+1) + r = 6 * q + r + 6 by omega, step]
    nlinarith

private lemma closed (n : ℕ) (hn : 0 < n) :
    12 * a n = 8 + 3 * 2 ^ (n + 1) + 4 ^ n := by
  have := dvd_pow_self 2 hn.ne'
  have : ¬3 ∣ 2 ^ n := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have e := formula (2^n / 6) (2^n % 6) (by omega)
  rw [Nat.div_add_mod] at e
  rw [show a n = f (2 ^ n) by simp [a, f], e, ← pow_right_comm]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a274232.main := by
  refine ⟨closed, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := closed (m + 1) (by omega)
  have := closed (m + 2) (by omega)
  have := closed (m + 3) (by omega)
  have := closed (m + 4) (by omega)
  simp only [Nat.reduceSubDiff, pow_succ] at *
  omega

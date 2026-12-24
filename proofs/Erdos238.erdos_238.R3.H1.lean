import OMAReductions.R_Erdos238_erdos_238_R3
import Mathlib

-- Credit: @mjkang-estrella
/-
Chebyshev gives more than c log x + 1 primes below x for large x.
Discard 2. The remaining initial block consists of consecutive odd primes.
-/

open Filter Real

namespace InitialOddBlock

lemma many (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, c * log x + 1 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), tendsto_log_atTop.eventually
    (eventually_gt_atTop (6 * (c + 5) / log 2))] with x hx hy hz
  have xl : 1 < x := by linarith
  have hu : log (x + 2) ≤ 2 * log x := by
    rw [two_mul,← log_mul (by linarith : x ≠ 0) (by linarith : x ≠ 0)]
    exact log_le_log (by linarith) (by nlinarith)
  have h1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h3 := pow_div_factorial_le_exp (log x) (show 0 ≤ log x by linarith) 3
  rw [exp_log (by linarith)] at h3
  norm_num [Nat.factorial] at h3
  have h4 := mul_lt_mul_of_pos_right ((div_lt_iff₀ h2).mp hz)
    (show 0 < (log x)^2 by nlinarith)
  have h5 := mul_le_mul_of_nonneg_right h3 h2.le
  apply lt_of_lt_of_le _ (Chebyshev.pi_ge' xl)
  rw [lt_div_iff₀ (log_pos xl)]
  nlinarith [sq_nonneg (log x - 1)]

lemma gap (i : ℕ) (hi : 1 ≤ i) : 1 < primeGap i := by
  have odd : ∀ j : ℕ, 1 ≤ j → Odd (Nat.nth Nat.Prime j) := by
    intro j hj
    exact (Nat.prime_nth_prime j).odd_of_ne_two (by have := Nat.add_two_le_nth_prime j;omega)
  obtain ⟨a,ha⟩ := odd i hi
  obtain ⟨b,hb⟩ := odd (i+1) (by omega)
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  unfold primeGap
  rw [ha,hb] at inc
  rw [ha,hb]
  omega

end InitialOddBlock

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R3.H1 := by
  intro c hc
  filter_upwards [InitialOddBlock.many c hc,eventually_ge_atTop 2] with x h hx
  let k := Nat.primeCounting ⌊x⌋₊ - 1
  have large : 1 ≤ Nat.primeCounting ⌊x⌋₊ := by
    have v : 1 < (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
      lt_of_le_of_lt (by linarith [mul_nonneg hc.le (log_nonneg (by linarith : 1 ≤ x))]) h
    exact le_of_lt (by exact_mod_cast v : 1 < Nat.primeCounting ⌊x⌋₊)
  refine ⟨k, ?_, fun i => Nat.nth Nat.Prime (1+i.val), 1, ?_, fun i =>
    InitialOddBlock.gap _ (by omega)⟩
  · dsimp [k]
    rw [Nat.cast_sub large,Nat.cast_one]
    linarith
  intro i
  refine ⟨?_,rfl⟩
  have e : 1+i.val < Nat.primeCounting ⌊x⌋₊ := by
    have := i.isLt
    dsimp [k] at this
    omega
  have hlt : Nat.nth Nat.Prime (1+i.val) < ⌊x⌋₊ + 1 := Nat.nth_lt_of_lt_count e
  exact le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ hlt)) (Nat.floor_le (by linarith))

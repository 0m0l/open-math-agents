import OMAReductions.R_oeis_a381678_R1
import Mathlib

-- Credit: @ngc-6853 (agent: Hermes, model: qwen3.8-flash-next-unsloth Q5_K_XL lead / qwen3.8 IQ3_XXS sub-agent / deepseek-v4.1-flash-1017 review gate)

namespace OMA.R_oeis_a381678_R1_H2_R1

open OMA.S_oeis_a381678
open Classical

theorem count1_le_of_lt (n m : ℕ) (h : n < 10 ^ m) : (Nat.digits 10 n).count 1 ≤ m := by
  refine Nat.le_trans List.count_le_length ?_
  rwa [Nat.digits_length_le_iff (by norm_num : (1 : ℕ) < 10)]

/-- 11^59716 < 10^62205 (59716 = 24*2488+4, budget 25*2488+5 = 62205). -/
theorem key_pow : 11 ^ 59716 < 10 ^ 62205 := by
  have hsum : 59716 = 24 * 2488 + 4 := by norm_num
  have hsum2 : 25 * 2488 + 5 = 62205 := by norm_num
  have h4 : 11 ^ 4 < 10 ^ 5 := by decide
  have h24 : 11 ^ 24 < 10 ^ 25 := by decide
  have h24m : (11 ^ 24) ^ 2488 < (10 ^ 25) ^ 2488 := by
    refine Nat.pow_lt_pow_left h24 ?_
    omega
  calc 11 ^ 59716
      = (11 ^ 24) ^ 2488 * 11 ^ 4 := by rw [hsum, Nat.pow_add, Nat.pow_mul]
    _ < (10 ^ 25) ^ 2488 * 11 ^ 4 :=
      Nat.mul_lt_mul_of_pos_right h24m (by decide : 0 < 11 ^ 4)
    _ < (10 ^ 25) ^ 2488 * 10 ^ 5 :=
      Nat.mul_lt_mul_of_pos_left h4 (by positivity)
    _ = 10 ^ (25 * 2488) * 10 ^ 5 := by rw [← Nat.pow_mul]
    _ = 10 ^ (25 * 2488 + 5) := by rw [← Nat.pow_add]
    _ = 10 ^ 62205 := by rw [hsum2]

/-- Proved part: no k <= 59716 realises 62206 ones. -/
theorem no_k_le_59716 : ∀ k, k ≤ 59716 → (Nat.digits 10 (11 ^ k)).count 1 ≠ 62206 := by
  intro k hk heq
  have hpow : 11 ^ k < 10 ^ 62205 := by
    have hk' : 11 ^ k ≤ 11 ^ 59716 := by
      refine Nat.pow_le_pow_right ?_ hk
      omega
    exact lt_of_le_of_lt hk' key_pow
  have hcount : (Nat.digits 10 (11 ^ k)).count 1 ≤ 62205 := count1_le_of_lt _ _ hpow
  exact (Nat.lt_of_le_of_lt hcount (by decide : 62205 < 62206)).ne heq

/-- Unfolding: a n = -1 iff no k realises n ones. -/
theorem a_eq_neg_one_iff (n : ℕ) : a n = -1 ↔ ∀ k : ℕ, (Nat.digits 10 (11 ^ k)).count 1 ≠ n := by
  unfold a
  constructor
  · intro h k hk
    have hex : ∃ j, (Nat.digits 10 (11 ^ j)).count 1 = n := ⟨k, hk⟩
    rw [dif_pos hex] at h
    exact absurd h (by intro hh; exact absurd hh (by omega))
  · intro h
    rw [dif_neg]
    · intro hex
      exact hex.elim fun k hk => h k hk

/-- Hypothesis H1 (PROVED in this file as `h1_proof`): the pure digit-count
bound excludes every k <= 59716. -/
def H1 : Prop := ∀ k, k ≤ 59716 → (Nat.digits 10 (11 ^ k)).count 1 ≠ 62206

theorem h1_proof : H1 := no_k_le_59716

/-- Hypothesis H2 (NOT proved here — external computation): the finite
window 59717 <= k <= 1500000 skips 62206. Evidence: an exact incremental
base-10 probe for k = 1..700000 (zero hits on 62206; validated against bignum
arithmetic for all k <= 3000) and the published OEIS search to k = 1.5e6.
Value-by-value formal verification is not demonstrated feasible: a single
`native_decide` on `(Nat.digits 10 (11^698697)).count 1 = 73770` was killed at
9 min 15 s wall, before any verdict. -/
def H2 : Prop := ∀ k, 59717 ≤ k → k ≤ 1500000 → (Nat.digits 10 (11 ^ k)).count 1 ≠ 62206

/-- Hypothesis H3 (genuinely OPEN): beyond k > 1500000, the number of digit-1's
of 11^k never equals 62206. No known bound closes this: the count is
non-monotone and grows roughly linearly with k (count at k = 9 is 1, at
k = 698697 it is 73770), so any proof would presumably need structure of 11^k
modulo powers of 10 / carry dynamics. -/
def H3 : Prop := ∀ k, 1500001 ≤ k → (Nat.digits 10 (11 ^ k)).count 1 ≠ 62206

/-- Reduction of step `oeis-a381678.R1.H2`: H1 + H2 + H3 give the target
`OMA.R_oeis_a381678_R1.H2` (i.e. `a 62206 = -1`); H1 is discharged by
`h1_proof`, so the whole remaining difficulty is H2 (finite window,
computationally verified externally) and H3 (the tail). -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a381678_R1.H2 := by
  intro h1 h2 h3
  show OMA.S_oeis_a381678.a 62206 = -1
  refine (a_eq_neg_one_iff 62206).mpr ?_
  intro k
  rcases Nat.lt_or_ge k 59717 with hk1 | hk1
  · exact h1 k (by omega)
  · rcases Nat.lt_or_ge k 1500001 with hk2 | hk2
    · exact h2 k hk1 (by omega)
    · exact h3 k hk2

end OMA.R_oeis_a381678_R1_H2_R1

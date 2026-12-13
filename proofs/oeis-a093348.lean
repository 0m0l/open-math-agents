import OMAStatements.S_oeis_a093348
import Mathlib
open OMA.S_oeis_a093348

def Gq (m N : ℕ) : ℕ := ∑ k ∈ Finset.range N, 4 * 5 ^ k * ((m / 5 ^ (k + 1)) % 2)
lemma S1 (m N M : ℕ) (hm : m < 5 ^ (N + 1)) : Gq m (N + M) = Gq m N := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [← ih, ← add_assoc, Gq, Finset.sum_range_succ,
      Nat.div_eq_of_lt (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [Gq]
lemma S2 (m N : ℕ) (h : m < 5 ^ (N + 1)) : Gq m (m + 1) = Gq m N := by
  rw [← S1 m (m + 1) N ((Nat.lt_pow_self (by norm_num)).trans' (by omega)), add_comm, S1 m N _ h]
lemma S4 (m j : ℕ) : Gq (m + 5 ^ j) j + Gq m j + 1 = 5 ^ j := by
  have h : ∀ j, ∑ k ∈ Finset.range j, 4 * 5 ^ k + 1 = 5 ^ j := fun j => by
    induction j <;> simp [Finset.sum_range_succ, pow_succ, *] <;> omega
  conv_rhs => rw [← h]
  rw [Gq, Gq, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hk)
  rw [← mul_add, Nat.succ_eq_add_one, pow_add, Nat.add_mul_div_left _ _ (by positivity)]
  have := Nat.odd_iff.1 (Odd.pow (n := i) (by decide : Odd 5))
  convert mul_one (4 * 5 ^ k)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a093348.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n.eq_zero_or_pos with rfl | hpos
    · simp [a]
    have hle := Nat.pow_log_le_self 5 hpos.ne'
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 5) n
    rw [a, dif_neg (by omega), Nat.add_sub_cancel]
    generalize Nat.log 5 n = j at *
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hle
    have := Nat.odd_iff.1 (Odd.pow (n := j) (by decide : Odd 5))
    rw [show n + 1 - 5 ^ j = m + 1 by omega, ih m (by omega)]
    change _ - ((m % 2 + Gq m (m + 1) : ℕ) : ℤ) = ((n % 2 + Gq n (n + 1) : ℕ) : ℤ)
    have e := S4 m j
    rw [← hm] at e
    rw [S2 n j hlt, S2 m j (by omega)]
    zify at *
    omega

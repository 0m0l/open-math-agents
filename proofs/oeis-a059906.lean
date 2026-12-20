import OMAStatements.S_oeis_a059906
import Mathlib

namespace OMA.A059906Proof

open OMA.S_oeis_a059906 Nat Finset Real

def c (k : ℕ) : ℤ := (-1 : ℤ) ^ k * 2 ^ (k / 2)

def H (n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, c k * ((n / 2 ^ k : ℕ) : ℤ)

def E (v : ℕ) : ℤ := if v % 2 = 0 then 2 ^ (v / 2) else 0

theorem c_odd (i : ℕ) : c (2 * i + 1) = -2 ^ i := by
  unfold c
  rw [Odd.neg_one_pow ⟨i, rfl⟩, show (2 * i + 1) / 2 = i by omega]
  ring

theorem c_even (i : ℕ) : c (2 * i + 2) = 2 ^ (i + 1) := by
  unfold c
  rw [Even.neg_one_pow ⟨i + 1, by ring⟩, show (2 * i + 2) / 2 = i + 1 by omega]
  ring

theorem csum (i : ℕ) :
    (1 + ∑ k ∈ Icc 1 (2 * i), c k = 2 ^ i) ∧
    (1 + ∑ k ∈ Icc 1 (2 * i + 1), c k = 0) := by
  induction i with
  | zero => exact ⟨by simp, by simp [c]⟩
  | succ i ih =>
    have e1 : 1 + ∑ k ∈ Icc 1 (2 * (i + 1)), c k = 2 ^ (i + 1) := by
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 from by ring,
        sum_Icc_succ_top (by omega), show 2 * i + 1 + 1 = 2 * i + 2 from rfl, c_even]
      linarith [ih.2]
    refine ⟨e1, ?_⟩
    rw [sum_Icc_succ_top (by omega), c_odd]
    linarith [e1]

theorem csum_E (v : ℕ) : 1 + ∑ k ∈ Icc 1 v, c k = E v := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, v = 2 * i ∨ v = 2 * i + 1 := ⟨v / 2, by omega⟩
  · rw [(csum i).1]; unfold E
    rw [if_pos (by omega), show 2 * i / 2 = i by omega]
  · rw [(csum i).2]; unfold E
    rw [if_neg (by omega)]

theorem H_succ (n : ℕ) :
    H (n + 1) = H n + ∑ k ∈ Icc 1 (padicValNat 2 (n + 1)), c k := by
  unfold H
  have hsplit : ∀ k ∈ Icc 1 (n + 1),
      c k * (((n + 1) / 2 ^ k : ℕ) : ℤ) =
        c k * ((n / 2 ^ k : ℕ) : ℤ) + (if 2 ^ k ∣ n + 1 then c k else 0) := by
    intro k _
    rw [succ_div]
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl hsplit, sum_add_distrib,
    sum_Icc_succ_top (by omega)]
  have hz : (n / 2 ^ (n + 1) : ℕ) = 0 :=
    div_eq_of_lt (lt_trans (lt_succ_self n) lt_two_pow_self)
  rw [hz, ← sum_filter]
  have hf : (Icc 1 (n + 1)).filter (fun k => 2 ^ k ∣ n + 1) =
      Icc 1 (padicValNat 2 (n + 1)) := by
    ext k
    simp only [mem_filter, mem_Icc]
    rw [padicValNat_dvd_iff_le (by omega)]
    have := le_of_dvd (succ_pos n) (pow_padicValNat_dvd (p := 2) (n := n + 1))
    have := @lt_two_pow_self (padicValNat 2 (n + 1))
    omega
  rw [hf]
  push_cast
  ring

theorem G_eq (n : ℕ) : ∑ k ∈ Icc 1 n, E (padicValNat 2 k) = n + H n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, H_succ, ← csum_E]
    push_cast
    ring

theorem pairs (n N : ℕ) :
    ∑ k ∈ Icc 1 (2 * N), c k * ((n / 2 ^ k : ℕ) : ℤ) =
      -∑ j ∈ range N, (((n / 2 ^ (2 * j + 1) % 2 : ℕ) : ℤ)) * 2 ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 from by ring,
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih,
      sum_range_succ, show 2 * N + 1 + 1 = 2 * N + 2 from rfl, c_odd, c_even]
    have hq : n / 2 ^ (2 * N + 2) = n / 2 ^ (2 * N + 1) / 2 := by
      rw [div_div_eq_div_mul, ← pow_succ]
    rw [hq]
    have hm := mod_add_div (n / 2 ^ (2 * N + 1)) 2
    have hm' : (((n / 2 ^ (2 * N + 1) % 2 : ℕ) : ℤ)) +
        2 * (((n / 2 ^ (2 * N + 1) / 2 : ℕ) : ℤ)) = ((n / 2 ^ (2 * N + 1) : ℕ) : ℤ) := by
      exact_mod_cast hm
    rw [← hm']
    ring

theorem H_eq (n : ℕ) : H n = -(a n : ℤ) := by
  have hsub : Icc 1 n ⊆ Icc 1 (2 * n) := by
    intro k hk
    rw [mem_Icc] at hk ⊢
    omega
  unfold H
  rw [sum_subset hsub, pairs]
  · unfold a
    push_cast
    rfl
  · intro k hk hk'
    rw [mem_Icc] at hk hk'
    have hlt : n < 2 ^ k :=
      lt_of_lt_of_le lt_two_pow_self (pow_le_pow_right (by norm_num) (by omega))
    rw [div_eq_of_lt hlt]
    simp

theorem sqrt_pow (v : ℕ) :
    (1 / 2 : ℝ) * (sqrt 2 ^ v + (-sqrt 2) ^ v) = ((E v : ℤ) : ℝ) := by
  have hs : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  obtain ⟨i, rfl | rfl⟩ : ∃ i, v = 2 * i ∨ v = 2 * i + 1 := ⟨v / 2, by omega⟩
  · unfold E
    rw [if_pos (by omega), show 2 * i / 2 = i by omega, pow_mul, pow_mul, neg_sq, hs]
    push_cast
    ring
  · unfold E
    rw [if_neg (by omega), Odd.neg_pow ⟨i, rfl⟩]
    push_cast
    ring

end OMA.A059906Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a059906.main := by
  intro n
  have h2 : ((OMA.S_oeis_a059906.a n : ℕ) : ℤ) = -OMA.A059906Proof.H n := by
    rw [OMA.A059906Proof.H_eq]; ring
  refine ⟨?_, ?_⟩
  · rw [mul_sum, sum_congr rfl (fun k _ => OMA.A059906Proof.sqrt_pow _),
      ← Int.cast_sum, OMA.A059906Proof.G_eq, OMA.A059906Proof.H_eq]
    push_cast
    ring
  · rw [h2]
    rfl

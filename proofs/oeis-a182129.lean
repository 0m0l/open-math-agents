import OMAStatements.S_oeis_a182129
import Mathlib
open OMA.S_oeis_a182129

theorem OMA.solution : type_of% @OMA.S_oeis_a182129.main := by
  intro n k hn _
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 ((tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1:ℝ) < 10)).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / (10 * 9 ^ n))))
  set B := max k ((9 * L0) ^ n)
  have hB : ∀ x ≤ B, f n x ≤ B := by
    intro x hx
    rcases x.eq_zero_or_pos with rfl | hx0
    · simp [f, show n ≠ 0 by omega]
    have h3 : f n x ≤ (9 * (Nat.digits 10 x).length) ^ n := Nat.pow_le_pow_left (by simpa [mul_comm] using List.sum_le_card_nsmul _ 9 fun d hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hd)) n
    by_cases hc : (Nat.digits 10 x).length < L0
    · exact h3.trans ((Nat.pow_le_pow_left (by omega) n).trans (le_max_right _ _))
    have h1 := hL0 _ (not_lt.1 hc)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    have key : ((10 * (9 * (Nat.digits 10 x).length) ^ n : ℕ) : ℝ) < ((10 ^ (Nat.digits 10 x).length : ℕ) : ℝ) := by
      push_cast
      rw [mul_pow]
      nlinarith
    have := Nat.base_pow_length_digits_le 10 x (by norm_num) (by omega)
    have : 10 * (9 * (Nat.digits 10 x).length) ^ n < 10 ^ (Nat.digits 10 x).length := by exact_mod_cast key
    omega
  have hiter : ∀ i, (f n)^[i] k ≤ B := fun i => by
    induction i with
    | zero => exact le_max_left _ _
    | succ i ih => rw [Function.iterate_succ_apply']; exact hB _ ih
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (B + 2)) (t := Finset.range (B + 1)) (by simp) fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hiter i))
  rcases hij.lt_or_gt with h | h
  exacts [⟨i, j, h, heq⟩, ⟨j, i, h, heq.symm⟩]

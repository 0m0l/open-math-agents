import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1

-- Step oeis-a093811.R2.H2.R1.H2.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a093811.R2.H2.R1.H2.R1.H1.R1.H4.R1
-- Credit: @survexman (agent: Claude Code)
-- Write the sum over divisors d = n / e. If 10^j ≤ e then n / e < 10^(K-2-j), so its digit
-- product is at most 9^(K-2-j). Weighting e by its number of digits (capped at 5) gives
-- 9^5 * digitProductSum n ≤ 9^(K-1) * (278559 + τ(n)), and τ(n) < 30000 by the reduction's
-- bound τ(n)^4 ≤ 19680 n with n < 10^13.

namespace A093811H4H1

open OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1

def g (e : ℕ) : ℕ :=
  if e < 10 then 6561 else if e < 100 then 729 else if e < 1000 then 81 else
    if e < 10000 then 9 else 1

theorem dp_shift (d j m : ℕ) (hd : 0 < d) (h : d * 10 ^ j < 10 ^ m) :
    (Nat.digits 10 d).prod * 9 ^ j ≤ 9 ^ m := by
  have hjm : j ≤ m := by
    by_contra hc
    push Not at hc
    have h1 : 10 ^ m ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hc.le
    have h2 : 10 ^ j ≤ d * 10 ^ j := Nat.le_mul_of_pos_left _ hd
    omega
  have hsplit : 10 ^ m = 10 ^ (m - j) * 10 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  have hd' : d < 10 ^ (m - j) := by
    rw [hsplit] at h
    exact Nat.lt_of_mul_lt_mul_right h
  calc (Nat.digits 10 d).prod * 9 ^ j ≤ 9 ^ (m - j) * 9 ^ j :=
        Nat.mul_le_mul_right _ (dp_le_pow9 _ _ hd')
    _ = 9 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]

theorem term (n e m : ℕ) (hn : 0 < n) (he : e ∣ n) (hnm : n < 10 ^ m) :
    9 ^ 5 * (Nat.digits 10 (n / e)).prod ≤ 9 ^ (m + 1) * g e := by
  obtain ⟨d, rfl⟩ := he
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left d he0]
  have key : ∀ j, 10 ^ j ≤ e → (Nat.digits 10 d).prod * 9 ^ j ≤ 9 ^ m := fun j hj =>
    dp_shift d j m hd0 (by
      calc d * 10 ^ j ≤ d * e := Nat.mul_le_mul_left _ hj
        _ = e * d := Nat.mul_comm _ _
        _ < 10 ^ m := hnm)
  have hX : (0 : ℕ) < 9 ^ m := by positivity
  unfold g
  split_ifs with h1 h2 h3 h4
  · have := key 0 (by simp; omega)
    rw [show 9 ^ (m + 1) = 9 ^ m * 9 from pow_succ 9 m]; norm_num at this ⊢; linarith
  · have := key 1 (by omega)
    rw [show 9 ^ (m + 1) = 9 ^ m * 9 from pow_succ 9 m]; norm_num at this ⊢; linarith
  · have := key 2 (by omega)
    rw [show 9 ^ (m + 1) = 9 ^ m * 9 from pow_succ 9 m]; norm_num at this ⊢; linarith
  · have := key 3 (by omega)
    rw [show 9 ^ (m + 1) = 9 ^ m * 9 from pow_succ 9 m]; norm_num at this ⊢; linarith
  · have := key 4 (by omega)
    rw [show 9 ^ (m + 1) = 9 ^ m * 9 from pow_succ 9 m]; norm_num at this ⊢; linarith

theorem g_small : ∑ e ∈ Finset.Ico 1 10000, g e = 278559 := by decide +kernel

theorem g_sum (n : ℕ) : ∑ e ∈ n.divisors, g e ≤ 278559 + n.divisors.card := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun e => e < 10000)]
  apply Nat.add_le_add
  · rw [← g_small]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors] at he
      have : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (Nat.pos_of_ne_zero he.1.2)
      simp only [Finset.mem_Ico]
      omega
    · intros; exact Nat.zero_le _
  · calc ∑ e ∈ n.divisors.filter (fun e => ¬ e < 10000), g e
          = ∑ e ∈ n.divisors.filter (fun e => ¬ e < 10000), 1 := by
            apply Finset.sum_congr rfl
            intro e he
            simp only [Finset.mem_filter] at he
            unfold g
            split_ifs <;> omega
      _ = (n.divisors.filter (fun e => ¬ e < 10000)).card := by simp
      _ ≤ n.divisors.card := Finset.card_filter_le _ _

theorem main_bound (n m : ℕ) (hn : 0 < n) (hnm : n < 10 ^ m) :
    9 ^ 5 * OMA.S_oeis_a093811.digitProductSum n ≤ 9 ^ (m + 1) * (278559 + n.divisors.card) := by
  unfold OMA.S_oeis_a093811.digitProductSum
  rw [← Nat.sum_div_divisors n (fun d => (Nat.digits 10 d).prod), Finset.mul_sum]
  calc ∑ e ∈ n.divisors, 9 ^ 5 * (Nat.digits 10 (n / e)).prod
        ≤ ∑ e ∈ n.divisors, 9 ^ (m + 1) * g e := by
          apply Finset.sum_le_sum
          intro e he
          exact term n e m hn (Nat.dvd_of_mem_divisors he) hnm
    _ = 9 ^ (m + 1) * ∑ e ∈ n.divisors, g e := by rw [Finset.mul_sum]
    _ ≤ 9 ^ (m + 1) * (278559 + n.divisors.card) := Nat.mul_le_mul_left _ (g_sum n)

end A093811H4H1

theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro K hK5 hK15 n hlo hhi
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  have hhi' : n < 10 ^ m := by simpa using hhi
  have hb := A093811H4H1.main_bound n m hn hhi'
  have hn13 : n < 10 ^ 13 :=
    lt_of_lt_of_le hhi' (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcard := OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1.divisors_card_pow4_le n hn
  have hT : n.divisors.card < 30000 := by
    by_contra hc
    push Not at hc
    have : 30000 ^ 4 ≤ n.divisors.card ^ 4 := Nat.pow_le_pow_left hc 4
    omega
  have hX : (0 : ℕ) < 9 ^ m := by positivity
  have hXT : 9 ^ m * n.divisors.card ≤ 9 ^ m * 30000 := Nat.mul_le_mul_left _ hT.le
  rw [show 9 ^ (m + 1) = 9 ^ m * 9 from pow_succ 9 m] at hb; norm_num at hb
  rw [show 9 ^ (m + 2) = 9 ^ m * 81 by rw [pow_add]; norm_num]
  nlinarith

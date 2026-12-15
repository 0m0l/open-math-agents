import OMAReductions.R_oeis_a087942_R1_H2_R1

namespace OMA.F1A087942

/-- `4 (2j+1) (2j+2)^2 < 2^j` for `j ≥ 19`. -/
theorem aux_pow (j : ℕ) (hj : 19 ≤ j) : 4 * (2 * j + 1) * (2 * j + 2) ^ 2 < 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 4 * (2 * (j + 1) + 1) * (2 * (j + 1) + 2) ^ 2 ≤
        2 * (4 * (2 * j + 1) * (2 * j + 2) ^ 2) := by nlinarith
    calc 4 * (2 * (j + 1) + 1) * (2 * (j + 1) + 2) ^ 2
        ≤ 2 * (4 * (2 * j + 1) * (2 * j + 2) ^ 2) := h
      _ < 2 * 2 ^ j := by omega
      _ = 2 ^ (j + 1) := by ring

/-- A proper prime power `p^k ≤ m` (`k ≥ 2`) is `b^k` with `b ≤ √m` and `k ≤ log₂ m`. -/
theorem card_le (m : ℕ) :
    ((Finset.range (m + 1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime)).card ≤
      Nat.sqrt m * Nat.log 2 m := by
  have hsub : (Finset.range (m + 1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime) ⊆
      ((Finset.Icc 1 (Nat.sqrt m)) ×ˢ (Finset.Icc 1 (Nat.log 2 m))).image
        (fun x => x.1 ^ x.2) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨hlt, ⟨p, k, hp, hk, rfl⟩, hnp⟩ := ha
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · obtain rfl : k = 1 := by omega
        exact absurd (by simpa using hp') hnp
      · exact h
    have hpk : p ^ k ≤ m := by omega
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨(p, k), ⟨⟨hp'.one_lt.le, ?_⟩, ⟨by omega, ?_⟩⟩, rfl⟩
    · rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp'.pos hk2
        _ ≤ m := hpk
    · apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
        _ ≤ m := hpk
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by simp [Finset.card_product]

/-- With `s = ⌊√m⌋ ≥ 10^6` and `L = ⌊log₂ m⌋ ≤ 2 ⌊log₂ s⌋ + 1`, the count is at most `s L`,
`log m < L + 1`, and `4 L (L+1)^2 < s`, so `2 · s L (L+1)^2 < s^2 / 2 ≤ m / 2`. -/
theorem H2_holds : OMA.R_oeis_a087942_R1_H2_R1.H2 := by
  intro m hm
  have hc := card_le m
  have hms : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
  have hsm : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have hmL : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hs6 : 10 ^ 6 ≤ Nat.sqrt m := by
    rw [Nat.le_sqrt]
    norm_num at hm ⊢
    omega
  have hm2 : m ≠ 0 := by norm_num at hm; omega
  have hLlt : ∀ e, m < 2 ^ e → Nat.log 2 m < e := fun e he => Nat.log_lt_of_lt_pow hm2 he
  generalize Nat.sqrt m = s at *
  generalize Nat.log 2 m = L at *
  have hj19 : 19 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by norm_num) (by norm_num at hs6 ⊢; omega)
  have h2j : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 (by omega)
  have hsj : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  generalize Nat.log 2 s = j at *
  have hLj : L ≤ 2 * j + 1 := by
    have hm2' : m < 2 ^ (2 * j + 2) := by
      calc m < (s + 1) * (s + 1) := hms
        _ ≤ 2 ^ (j + 1) * 2 ^ (j + 1) := Nat.mul_le_mul (Nat.succ_le_of_lt hsj) (Nat.succ_le_of_lt hsj)
        _ = 2 ^ (2 * j + 2) := by rw [← pow_add]; ring_nf
    have := hLlt _ hm2'
    omega
  have hkey : 4 * L * (L + 1) ^ 2 < s := by
    have hB : L + 1 ≤ 2 * j + 2 := by omega
    calc 4 * L * (L + 1) ^ 2 ≤ 4 * (2 * j + 1) * (2 * j + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hLj) (Nat.pow_le_pow_left hB 2)
      _ < 2 ^ j := aux_pow j hj19
      _ ≤ s := h2j
  have hnat : 4 * (s * L) * (L + 1) ^ 2 < m := by
    calc 4 * (s * L) * (L + 1) ^ 2 = s * (4 * L * (L + 1) ^ 2) := by ring
      _ < s * s := Nat.mul_lt_mul_of_pos_left hkey (by omega)
      _ ≤ m := hsm
  have hm1 : 1 ≤ m := by norm_num at hm; omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlog : Real.log m < L + 1 := by
    have h1 : Real.log m < Real.log ((2 : ℝ) ^ (L + 1)) :=
      Real.log_lt_log hm0 (by exact_mod_cast hmL)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hL0 : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2.le hL0
    push_cast at h1 h3
    linarith
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  have hcR : (((Finset.range (m + 1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime)).card : ℝ)
      ≤ ((s * L : ℕ) : ℝ) := by exact_mod_cast hc
  have hsq : Real.log m ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
  have hnatR : ((4 * (s * L) * (L + 1) ^ 2 : ℕ) : ℝ) < m := by exact_mod_cast hnat
  push_cast at hcR hnatR
  calc 2 * (((Finset.range (m + 1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime)).card : ℝ) *
        Real.log m ^ 2 ≤ 2 * ((s : ℝ) * L) * ((L : ℝ) + 1) ^ 2 :=
        mul_le_mul (by linarith) hsq (by positivity) (by positivity)
    _ < (m : ℝ) / 2 := by nlinarith

end OMA.F1A087942

theorem OMA.solution : OMA.R_oeis_a087942_R1_H2_R1.H2 := OMA.F1A087942.H2_holds

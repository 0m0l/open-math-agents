import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R1

/-! A reciprocal tail bound from dyadic counts by telescoping negative powers. -/

-- Credit: @longvvy

open Real Finset

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R1.H2 := by
  intro d C hd hC
  refine ⟨C / d * (2 : ℝ) ^ d, by positivity, ?_⟩
  intro A count t ht
  let S := A.filter (fun n : ℕ => t ≤ log (n : ℝ))
  let m := ⌈t / 2⌉₊
  let M := m + S.sup (Nat.log 2) + 1
  have ht0 : 0 < t := by linarith
  have hm : t / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hnpos (n : ℕ) (hn : n ∈ S) : n ≠ 0 := by
    have h := (mem_filter.mp hn).2
    rintro rfl
    simp only [Nat.cast_zero, log_zero] at h
    exact ht0.not_ge h
  -- For a contributing block, t < (j + 1) log 2 ≤ j + 1 forces j ≥ 1.
  have blocks (n : ℕ) (hn : n ∈ S) : Nat.log 2 n ∈ Ico m M := by
    refine mem_Ico.mpr ⟨Nat.ceil_le.mpr ?_, ?_⟩
    · have h : t < ((Nat.log 2 n : ℝ) + 1) * log 2 := by
        have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        have hlog := log_lt_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hnpos n hn))) hlt
        rw [log_pow, Nat.cast_add, Nat.cast_one] at hlog
        exact lt_of_le_of_lt (mem_filter.mp hn).2 hlog
      have h₂ : log 2 ≤ 1 := by
        linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h' := h.trans_le (mul_le_of_le_one_right (by positivity) h₂)
      have hj : 0 < Nat.log 2 n := Nat.cast_pos.mp (by linarith : (0 : ℝ) < Nat.log 2 n)
      have hj' : (1 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hj
      linarith
    · have h := le_sup (f := Nat.log 2) hn
      unfold M
      omega
  -- The derivative of x^(-d) bounds the cost of one block by a finite difference.
  let F (j : ℕ) := -(C / d * (j : ℝ) ^ (-d))
  have step (x : ℝ) (hx : 0 < x) :
      C / (x + 1) ^ (1 + d) ≤ -(C / d * (x + 1) ^ (-d)) - -(C / d * x ^ (-d)) := by
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (fun z => z ^ (-d))
      (fun z => -d * z ^ (-d - 1)) (show x < x + 1 by linarith)
      (fun z hz => (hasDerivAt_rpow_const (Or.inl (hx.trans_le hz.1).ne')).continuousAt.continuousWithinAt)
      (fun z hz => hasDerivAt_rpow_const (Or.inl (hx.trans hz.1).ne'))
    rw [add_sub_cancel_left, div_one] at he
    calc
      _ = C * (x + 1) ^ (-d - 1) := by
        rw [show -d - 1 = -(1 + d) by ring, rpow_neg (by positivity), div_eq_mul_inv]
      _ ≤ C * y ^ (-d - 1) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (hx.trans hy.1) hy.2.le (by linarith)) hC.le
      _ = -(C / d) * (-d * y ^ (-d - 1)) := by field_simp
      _ = _ := by rw [he]; ring
  rw [← sum_fiberwise_of_maps_to blocks]
  calc
    _ ≤ ∑ j ∈ Ico m M, (F (j + 1) - F j) := by
      refine sum_le_sum fun j hj => ?_
      have hj0 : 0 < (j : ℝ) := lt_of_lt_of_le (by positivity : 0 < t / 2)
        (hm.trans (Nat.cast_le.mpr (mem_Ico.mp hj).1))
      let T := S.filter (fun n => Nat.log 2 n = j)
      have lower (n : ℕ) (hn : n ∈ T) : 2 ^ j ≤ n := by
        obtain ⟨hs, he⟩ := mem_filter.mp hn
        rw [← he]
        exact Nat.pow_log_le_self 2 (hnpos n hs)
      have card : (T.card : ℝ) ≤ C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + d) := by
        refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (count j)
        intro n hn
        obtain ⟨hs, he⟩ := mem_filter.mp hn
        refine mem_filter.mpr ⟨(mem_filter.mp hs).1, lower n hn, ?_⟩
        rw [← he]
        exact Nat.lt_pow_succ_log_self (by decide) n
      calc
        _ ≤ ∑ _n ∈ T, ((2 : ℝ) ^ j)⁻¹ := by
          refine sum_le_sum fun n hn => ?_
          exact inv_anti₀ (by positivity) (by exact_mod_cast lower n hn)
        _ = (T.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ ((2 : ℝ) ^ j)⁻¹)
        _ = C / ((j : ℝ) + 1) ^ (1 + d) := by field_simp
        _ ≤ _ := by simpa only [F, Nat.cast_add, Nat.cast_one] using step j hj0
    _ = F M - F m := sum_Ico_sub F (by unfold M; omega)
    _ ≤ C / d * (m : ℝ) ^ (-d) := by
      unfold F
      have h : 0 ≤ C / d * (M : ℝ) ^ (-d) := by positivity
      linarith
    _ ≤ C / d * (t / 2) ^ (-d) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hm (by linarith)) (by positivity)
    _ = _ := by rw [rpow_neg (by positivity), div_rpow ht0.le (by norm_num), inv_div, ← mul_div_assoc]

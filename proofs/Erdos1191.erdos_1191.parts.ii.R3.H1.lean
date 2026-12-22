import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R3

/-!
Bridge lemma: the integer lower bound with the binary logarithm gives a positive liminf.
For large x, floor(log2 x) <= 2 log x and log x >= 1, so with the real exponent c + 1 the
expression is at least 1 / (k * 2^c).
-/

open Filter Real

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R3.H1 := by
  rintro ⟨A, hinf, hsid, c, k, N, h⟩
  refine ⟨A, hinf, hsid, (c : ℝ) + 1, by positivity, ?_⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 := h (N + 1) (Nat.le_succ N)
      simp at h0
    · exact hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hεpos : (0 : ℝ) < 1 / ((k : ℝ) * 2 ^ c) := by positivity
  have key : ∀ᶠ x : ℕ in atTop, ENNReal.ofReal (1 / ((k : ℝ) * 2 ^ c)) ≤ ENNReal.ofReal
      (((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) *
        Real.log x ^ ((c : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop (max N 3)] with x hx
    apply ENNReal.ofReal_le_ofReal
    have hxN : N ≤ x := le_trans (le_max_left _ _) hx
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
    have hx3' : (3 : ℝ) ≤ x := by exact_mod_cast hx3
    have hxpos : (0 : ℝ) < x := by linarith
    have hnat := h x hxN
    generalize hadef : (A ∩ Set.Icc 1 x).ncard = a0 at hnat ⊢
    have ha0 : (0 : ℝ) ≤ (a0 : ℝ) := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := Nat.cast_nonneg _
    have hreal : (x : ℝ) ≤ ((k : ℝ) * a0 * (Nat.log 2 x : ℝ) ^ c) ^ 2 := by
      have h1 : ((x : ℕ) : ℝ) ≤ ((k ^ 2 * a0 ^ 2 * Nat.log 2 x ^ (2 * c) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h1
      calc (x : ℝ) ≤ _ := h1
        _ = ((k : ℝ) * a0 * (Nat.log 2 x : ℝ) ^ c) ^ 2 := by ring
    have hlog1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hxpos]
      have h9 := Real.exp_one_lt_d9
      linarith
    have hLlog : (Nat.log 2 x : ℝ) ≤ 2 * Real.log x := by
      have h2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
      have h2' : (2 : ℝ) ^ Nat.log 2 x ≤ x := by exact_mod_cast h2
      have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 x) ≤ Real.log x :=
        Real.log_le_log (by positivity) h2'
      rw [Real.log_pow] at h3
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
        have h9 := Real.log_two_gt_d9
        linarith
      nlinarith
    have hs0 : 0 < (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hs2 : ((x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      norm_num
    generalize (x : ℝ) ^ (1 / 2 : ℝ) = s at hs0 hs2 ⊢
    have hnn : 0 ≤ (k : ℝ) * a0 * (Nat.log 2 x : ℝ) ^ c := by positivity
    have hsle : s ≤ (k : ℝ) * a0 * (Nat.log 2 x : ℝ) ^ c := by
      by_contra hlt
      push Not at hlt
      have h4 := pow_lt_pow_left₀ hlt hnn (two_ne_zero)
      linarith
    have hLc : (Nat.log 2 x : ℝ) ^ c ≤ (2 * Real.log x) ^ c :=
      pow_le_pow_left₀ hL0 hLlog c
    have hl0 : 0 ≤ Real.log x := by linarith
    have hsle2 : s ≤ (k : ℝ) * 2 ^ c * a0 * Real.log x ^ c := by
      calc s ≤ (k : ℝ) * a0 * (Nat.log 2 x : ℝ) ^ c := hsle
        _ ≤ (k : ℝ) * a0 * (2 * Real.log x) ^ c :=
          mul_le_mul_of_nonneg_left hLc (by positivity)
        _ = (k : ℝ) * 2 ^ c * a0 * Real.log x ^ c := by rw [mul_pow]; ring
    have hexp : Real.log x ^ ((c : ℝ) + 1) = Real.log x ^ (c + 1) := by
      rw [show ((c : ℝ) + 1) = ((c + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hexp]
    generalize Real.log x = l at hlog1 hl0 hsle2 ⊢
    have hlc0 : 0 ≤ l ^ c := pow_nonneg hl0 c
    have hstep : (a0 : ℝ) / s * l ^ c ≤ (a0 : ℝ) / s * l ^ (c + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ]
      nlinarith
    refine le_trans ?_ hstep
    rw [div_le_iff₀ (by positivity)]
    have heq : (a0 : ℝ) / s * l ^ c * ((k : ℝ) * 2 ^ c) =
        ((k : ℝ) * 2 ^ c * a0 * l ^ c) / s := by
      field_simp
    rw [heq, le_div_iff₀ hs0]
    linarith
  calc (0 : ENNReal) < ENNReal.ofReal (1 / ((k : ℝ) * 2 ^ c)) := ENNReal.ofReal_pos.mpr hεpos
    _ ≤ _ := le_liminf_of_le (by isBoundedDefault) key

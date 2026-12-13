import OMAReductions.R_mo_361945_R1

open Filter

private lemma abs_sin_nat_mul_le (m : ℕ) (x : ℝ) : |Real.sin (m * x)| ≤ m * |Real.sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc |Real.sin (m * x) * Real.cos x + Real.cos (m * x) * Real.sin x|
        ≤ |Real.sin (m * x) * Real.cos x| + |Real.cos (m * x) * Real.sin x| := abs_add_le _ _
      _ = |Real.sin (m * x)| * |Real.cos x| + |Real.cos (m * x)| * |Real.sin x| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (m * x)| * 1 + 1 * |Real.sin x| := by
          gcongr
          · exact Real.abs_cos_le_one x
          · exact Real.abs_cos_le_one (m * x)
      _ ≤ (m : ℝ) * |Real.sin x| + |Real.sin x| := by linarith
      _ = ((m : ℝ) + 1) * |Real.sin x| := by ring

theorem OMA.solution : OMA.R_mo_361945_R1.H1 := by
  unfold OMA.R_mo_361945_R1.H1
  rw [frequently_atTop]
  intro M
  let k := max M 5
  let n := 2 * k + 1
  have hn5 : 5 ≤ n := by omega
  have hMn : M ≤ n := by omega
  by_cases h : OMA.S_mo_361945.exponent n ≤ 0
  · exact ⟨n, hMn, h⟩
  · refine ⟨n + 1, by omega, ?_⟩
    simp only [OMA.S_mo_361945.exponent] at h ⊢
    have htan : (n.factorial : ℝ) < Real.tan (n.factorial : ℝ) := by linarith
    have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hcos_ne : Real.cos (n.factorial : ℝ) ≠ 0 := by
      intro h0
      rw [Real.tan_eq_sin_div_cos, h0, div_zero] at htan
      linarith
    have hcos_lt : |Real.cos (n.factorial : ℝ)| < 1 / (n.factorial : ℝ) := by
      have htan_pos : 0 < Real.tan (n.factorial : ℝ) := hnf_pos.trans htan
      have hdiv : (n.factorial : ℝ) < 1 / |Real.cos (n.factorial : ℝ)| := by
        calc (n.factorial : ℝ) < Real.tan (n.factorial : ℝ) := htan
          _ ≤ |Real.tan (n.factorial : ℝ)| := le_abs_self _
          _ = |Real.sin (n.factorial : ℝ)| / |Real.cos (n.factorial : ℝ)| := by
              rw [Real.tan_eq_sin_div_cos, abs_div]
          _ ≤ 1 / |Real.cos (n.factorial : ℝ)| :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      have hca : 0 < |Real.cos (n.factorial : ℝ)| := abs_pos.mpr hcos_ne
      rw [lt_div_iff₀ hnf_pos]
      rw [lt_div_iff₀ hca] at hdiv
      linarith
    have hsin2 : |Real.sin (2 * (n.factorial : ℝ))| < 2 / (n.factorial : ℝ) := by
      rw [Real.sin_two_mul, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      calc 2 * (|Real.sin (n.factorial : ℝ)| * |Real.cos (n.factorial : ℝ)|)
          ≤ 2 * (1 * |Real.cos (n.factorial : ℝ)|) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = 2 * |Real.cos (n.factorial : ℝ)| := by ring
        _ < 2 * (1 / (n.factorial : ℝ)) := by linarith
        _ = 2 / (n.factorial : ℝ) := by ring
    have hfac_eq : ((n + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (2 * (n.factorial : ℝ)) := by
      rw [Nat.factorial_succ, show n + 1 = (k + 1) * 2 by omega]
      push_cast; ring
    have hsin_next : |Real.sin ((n + 1).factorial : ℝ)| < 1 / 2 := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : |Real.sin ((n + 1).factorial : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * |Real.sin (2 * (n.factorial : ℝ))| := by
        rw [hfac_eq]; exact abs_sin_nat_mul_le (k + 1) (2 * (n.factorial : ℝ))
      have h2 : ((k + 1 : ℕ) : ℝ) * |Real.sin (2 * (n.factorial : ℝ))| < ((k + 1 : ℕ) : ℝ) * (2 / (n.factorial : ℝ)) :=
        mul_lt_mul_of_pos_left hsin2 hk1
      have h3 : ((k + 1 : ℕ) : ℝ) * (2 / (n.factorial : ℝ)) = ((n + 1 : ℕ) : ℝ) / (n.factorial : ℝ) := by
        have hn1 : n + 1 = (k + 1) * 2 := by omega
        push_cast [hn1]; ring
      have hnat : 2 * (n + 1) < n.factorial := by
        obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hstep1 : n.factorial = n * (n - 1) * m.factorial := by
          rw [hm, show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have hpos : 1 ≤ m.factorial := Nat.factorial_pos m
        have hle : n * (n - 1) ≤ n.factorial := by rw [hstep1]; exact Nat.le_mul_of_pos_right _ hpos
        have h4n : 4 * n ≤ n * (n - 1) := by
          have h4 : 4 ≤ n - 1 := by omega
          calc 4 * n = n * 4 := Nat.mul_comm 4 n
            _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h4
        omega
      have h4 : ((n + 1 : ℕ) : ℝ) / (n.factorial : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hnf_pos (by norm_num : (0 : ℝ) < 2)]
        have : (2 * ((n + 1 : ℕ) : ℝ)) < (n.factorial : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    have hcos_next : 1 / 2 < |Real.cos ((n + 1).factorial : ℝ)| := by
      have hsq : Real.sin ((n + 1).factorial : ℝ) ^ 2 + Real.cos ((n + 1).factorial : ℝ) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      have hsin_sq : Real.sin ((n + 1).factorial : ℝ) ^ 2 < 1 / 4 := by
        have h0 : 0 ≤ |Real.sin ((n + 1).factorial : ℝ)| := abs_nonneg _
        have hsq_abs : Real.sin ((n + 1).factorial : ℝ) ^ 2 = |Real.sin ((n + 1).factorial : ℝ)| ^ 2 :=
          (sq_abs _).symm
        nlinarith
      have hcos_sq : 1 / 4 < |Real.cos ((n + 1).factorial : ℝ)| ^ 2 := by
        rw [sq_abs]; linarith
      have hca : 0 ≤ |Real.cos ((n + 1).factorial : ℝ)| := abs_nonneg _
      nlinarith
    have htan_lt : Real.tan ((n + 1).factorial : ℝ) < 1 := by
      calc Real.tan ((n + 1).factorial : ℝ)
          ≤ |Real.tan ((n + 1).factorial : ℝ)| := le_abs_self _
        _ = |Real.sin ((n + 1).factorial : ℝ)| / |Real.cos ((n + 1).factorial : ℝ)| := by
            rw [Real.tan_eq_sin_div_cos, abs_div]
        _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1_le : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 1)
    linarith

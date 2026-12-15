import OMAStatements.S_arxiv_2103_02115

open OMA.S_arxiv_2103_02115

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  have hn_pos_int : (0 : ℤ) < n := by
    have : (0 : ℤ) ≤ t ^ 2 := sq_nonneg t
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_int
  have hdisc_ge : (1 : ℝ) ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ 4 * (n : ℤ) - t ^ 2 := by linarith
    exact_mod_cast h1
  have hdisc_nonneg : 0 ≤ 4 * (n : ℝ) - (t : ℝ) ^ 2 := by linarith
  set s : ℝ := Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2)
  have hs_ge : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hdisc_ge
  have hs_nonneg : 0 ≤ s := by linarith
  let u := quadraticRoot t n 1
  let v := quadraticRoot t n (-1)
  have huv_eq : u - v = ⟨0, s⟩ := by
    apply Complex.ext <;> simp [u, v, quadraticRoot, s] <;> ring
  have huv_norm : ‖u - v‖ = s := by
    rw [huv_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [zero_mul, zero_add, ← sq]
    rw [zero_pow two_ne_zero, zero_add]
    exact Real.sqrt_sq hs_nonneg
  have hu_normSq : Complex.normSq u = (n : ℝ) := by
    rw [Complex.normSq_apply]
    simp only [u, quadraticRoot, one_mul, ← sq]
    have hsq : s ^ 2 = 4 * (n : ℝ) - (t : ℝ) ^ 2 := Real.sq_sqrt hdisc_nonneg
    change ((t : ℝ) / 2) ^ 2 + (s / 2) ^ 2 = (n : ℝ)
    linarith
  have hv_normSq : Complex.normSq v = (n : ℝ) := by
    rw [Complex.normSq_apply]
    simp only [v, quadraticRoot, neg_one_mul, ← sq]
    have hsq : s ^ 2 = 4 * (n : ℝ) - (t : ℝ) ^ 2 := Real.sq_sqrt hdisc_nonneg
    change ((t : ℝ) / 2) ^ 2 + (-s / 2) ^ 2 = (n : ℝ)
    linarith
  have hu_norm : ‖u‖ = Real.sqrt n := by
    rw [Complex.norm_def, hu_normSq]
  have hv_norm : ‖v‖ = Real.sqrt n := by
    rw [Complex.norm_def, hv_normSq]
  have htrace_le : ‖traceFactor k t n‖ ≤ 2 * (Real.sqrt n) ^ (k - 1) := by
    change ‖(u ^ (k - 1) - v ^ (k - 1)) / (u - v)‖ ≤ _
    rw [norm_div, huv_norm]
    have hnum : ‖u ^ (k - 1) - v ^ (k - 1)‖ ≤ 2 * (Real.sqrt n) ^ (k - 1) := by
      calc
        ‖u ^ (k - 1) - v ^ (k - 1)‖
          ≤ ‖u ^ (k - 1)‖ + ‖v ^ (k - 1)‖ := norm_sub_le _ _
        _ = ‖u‖ ^ (k - 1) + ‖v‖ ^ (k - 1) := by rw [norm_pow, norm_pow]
        _ = 2 * (Real.sqrt n) ^ (k - 1) := by rw [hu_norm, hv_norm]; ring
    calc
      ‖u ^ (k - 1) - v ^ (k - 1)‖ / s
        ≤ (2 * (Real.sqrt n) ^ (k - 1)) / s := div_le_div_of_nonneg_right hnum hs_nonneg
      _ ≤ (2 * (Real.sqrt n) ^ (k - 1)) / 1 := by
          refine div_le_div_of_nonneg_left (by positivity) zero_lt_one hs_ge
      _ = 2 * (Real.sqrt n) ^ (k - 1) := div_one _
  have hrpow_eq : (Real.sqrt n) ^ (k - 1) = (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  have hexp_pos : 0 < ((k : ℝ) - 1) / 2 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hstrict : (n : ℝ) ^ (((k : ℝ) - 1) / 2) < (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) :=
    Real.rpow_lt_rpow hn_pos.le (by linarith) hexp_pos
  rw [hrpow_eq] at htrace_le
  linarith

import OMAStatements.S_mo_384541

open OMA.S_mo_384541

private theorem self_value (N : ℕ) (t : ℝ) :
    nagataSelf N t = 9 - (N : ℝ) * t ^ 2 := by
  simp [nagataSelf, blPair, pow_two, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem square_order {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 < b ^ 2 ↔ a < b := by
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg ha hb)]
  · intro h
    have hs : 0 < b := lt_of_le_of_lt ha h
    nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos ha hs)]

private theorem sqrt_positive {N : ℕ} (hN : 1 ≤ N) : 0 < Real.sqrt N := by
  apply Real.sqrt_pos.2
  exact_mod_cast hN

private theorem square_threshold {N : ℕ} {t c : ℝ} (hN : 1 ≤ N)
    (ht : 0 ≤ t) (hc : 0 ≤ c) :
    0 < c ^ 2 - (N : ℝ) * t ^ 2 ↔ t < c / Real.sqrt N := by
  have hs := sqrt_positive hN
  have he : (Real.sqrt N * t) ^ 2 = (N : ℝ) * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)]
  rw [lt_div_iff₀ hs, mul_comm t, ← square_order (mul_nonneg hs.le ht) hc, he]
  exact sub_pos

private theorem curve_value {N : ℕ} (t d : ℝ) (m : Fin N → ℝ) :
    nagataCurve t d m = 3 * d - t * ∑ j, m j := by
  simp [nagataCurve, blPair, Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_384541.main := by
  have positive (N : ℕ) (t : ℝ) (hN : 1 ≤ N) (ht : 0 ≤ t) :
      0 < nagataSelf N t ↔ t < 3 / Real.sqrt N := by
    rw [self_value]
    convert square_threshold hN ht (show (0 : ℝ) ≤ 3 by norm_num) using 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N t hN ht
    refine ⟨self_value N t, positive N t hN ht, ?_, ?_, ?_, ?_⟩
    · have hs := sqrt_positive hN
      have he : (Real.sqrt N * t) ^ 2 = (N : ℝ) * t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)]
      rw [self_value, eq_div_iff hs.ne', mul_comm t]
      constructor
      · intro h
        have hz : (Real.sqrt N * t - 3) * (Real.sqrt N * t + 3) = 0 := by
          linear_combination -h + he
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
          (ne_of_gt (by positivity)))
      · intro h
        rw [h] at he
        linarith
    · norm_num [blPair]
    · intro j
      classical
      simp [blPair, mul_ite]
    · simp [blPair, Finset.sum_const, nsmul_eq_mul]
      ring
  · intro N d m hN hd hm hv
    let S : ℕ := ∑ j, m j
    have hS : 0 < S := hm
    have hSr : (0 : ℝ) < S := by exact_mod_cast hS
    have hSq : (0 : ℚ) < S := by exact_mod_cast hS
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    have hN' : 1 ≤ N := by omega
    have hs := sqrt_positive hN'
    have hv' : (N : ℝ) * (d : ℝ) ^ 2 < (S : ℝ) ^ 2 := by
      exact_mod_cast hv
    have hsd : Real.sqrt N * (d : ℝ) < S := by
      apply (square_order (mul_nonneg hs.le hdr.le) hSr.le).mp
      rwa [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)]
    dsimp only
    change 0 < (((3 * d : ℚ) / S : ℚ) : ℝ) ∧ _
    have ht : (0 : ℝ) < 3 * d / S := by positivity
    have hb : 3 * (d : ℝ) / S < 3 / Real.sqrt N := by
      apply (div_lt_div_iff₀ hSr hs).2
      calc
        3 * (d : ℝ) * Real.sqrt N = 3 * (Real.sqrt N * d) := by ring
        _ < 3 * S := mul_lt_mul_of_pos_left hsd (by norm_num)
    have hcast : (∑ j : Fin N, (m j : ℝ)) = (S : ℝ) := by simp [S]
    have hcastq : (∑ j : Fin N, (m j : ℚ)) = (S : ℚ) := by simp [S]
    push_cast
    simp only [hcast, hcastq]
    refine ⟨ht, hb, ?_, (positive N _ hN' ht.le).2 hb, ?_⟩
    · rw [curve_value, hcast, div_mul_cancel₀ _ hSr.ne', sub_self]
    · rw [mul_comm, div_mul_cancel₀ _ hSq.ne']
  · intro N d m hN _
    have hn : (0 : ℚ) < N := by exact_mod_cast hN
    have he : (((N * m : ℕ) : ℚ) ^ 2) =
        (N : ℚ) * ((N : ℚ) * (m : ℚ) ^ 2) := by push_cast; ring
    rw [he, mul_lt_mul_iff_right₀ hn]
    exact_mod_cast (Iff.rfl : (d ^ 2 < N * m ^ 2) ↔ d ^ 2 < N * m ^ 2)
  · norm_num [self_value, curve_value, Finset.sum_const, nsmul_eq_mul]
  · intro N t hN ht
    have hv : blPair 6 (fun _ : Fin N => t + 1) 6 (fun _ : Fin N => t + 1) =
        36 - (N : ℝ) * (t + 1) ^ 2 := by
      simp [blPair, Finset.sum_const, nsmul_eq_mul, pow_two]
      ring
    refine ⟨hv, ?_⟩
    have hh := square_threshold hN (show 0 ≤ t + 1 by positivity)
      (show (0 : ℝ) ≤ 6 by norm_num)
    norm_num at hh
    rw [hv, sub_pos, hh]
    constructor <;> intro h <;> linarith
  · intro N hN
    have hn : (9 : ℝ) < N := by exact_mod_cast (show 9 < N by omega)
    have hs : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have hr : 3 < Real.sqrt N := by
      apply (square_order (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [hs]
      convert hn using 1 <;> norm_num
    have hp : (0 : ℝ) < N := by linarith
    have hsp : 0 < Real.sqrt N := by linarith
    constructor
    · apply (div_lt_div_iff₀ hp hsp).2
      nlinarith [mul_pos hsp (sub_pos.mpr hr)]
    · have hh : (3 : ℝ) / Real.sqrt N < 1 := (div_lt_iff₀ hsp).2 (by simpa using hr)
      have he : (6 : ℝ) / Real.sqrt N = 2 * (3 / Real.sqrt N) := by ring
      linarith

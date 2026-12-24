import OMAReductions.R_mo_363011_R1_H2_R1

private lemma exp_lo_five (x : ℝ) (hx0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx0 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_hi_five (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have h := Real.exp_bound (x := x) (n := 5) (by simpa [abs_of_nonneg hx0] using hx1)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hx0] at h
  have h1 := (abs_le.mp h).2
  linarith

private lemma omega_bounds (ω : ℝ) (hω : 0 < ω) (he : ω * Real.exp ω = 1) :
    (567 : ℝ) / 1000 < ω ∧ ω < 568 / 1000 := by
  have hlo : (567 : ℝ) / 1000 * Real.exp (567 / 1000) < 1 := by
    have := exp_hi_five (567 / 1000) (by norm_num) (by norm_num)
    norm_num at this
    linarith
  have hhi : (1 : ℝ) < 568 / 1000 * Real.exp (568 / 1000) := by
    have := exp_lo_five (568 / 1000) (by norm_num)
    norm_num at this
    linarith
  constructor
  · by_contra! h
    have hmul : ω * Real.exp ω ≤ (567 : ℝ) / 1000 * Real.exp (567 / 1000) :=
      mul_le_mul h (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (by norm_num)
    linarith
  · by_contra! h
    have hmul : (568 : ℝ) / 1000 * Real.exp (568 / 1000) ≤ ω * Real.exp ω :=
      mul_le_mul h (Real.exp_le_exp.mpr h) (Real.exp_pos _).le hω.le
    linarith

private lemma exp_interval (ω : ℝ) (ha : (567 : ℝ) / 1000 < ω) (hb : ω < 568 / 1000) :
    (2 : ℝ) / 5 < Real.exp (-(Real.pi * ω) / 2) ∧
      Real.exp (-(Real.pi * ω) / 2) < 7 / 17 := by
  have hωpos : (0 : ℝ) < ω := by linarith
  have hm1 : (3.14 : ℝ) * (567 / 1000) < Real.pi * ω := by
    calc (3.14 : ℝ) * (567 / 1000) < Real.pi * (567 / 1000) := by linarith [Real.pi_gt_d2]
      _ < Real.pi * ω := mul_lt_mul_of_pos_left ha (by linarith [Real.pi_gt_d2])
  have hm2 : Real.pi * ω < (3.15 : ℝ) * (568 / 1000) := by
    calc Real.pi * ω < (3.15 : ℝ) * ω := mul_lt_mul_of_pos_right Real.pi_lt_d2 hωpos
      _ < (3.15 : ℝ) * (568 / 1000) := by linarith
  have he1 : (17 : ℝ) / 7 < Real.exp (89 / 100) := by
    have := exp_lo_five (89 / 100) (by norm_num)
    norm_num at this
    linarith
  have he2 : Real.exp (895 / 1000) < (5 : ℝ) / 2 := by
    have := exp_hi_five (895 / 1000) (by norm_num) (by norm_num)
    norm_num at this
    linarith
  have hlo : (2 : ℝ) / 5 < Real.exp (-895 / 1000) := by
    rw [show (-895 : ℝ) / 1000 = -(895 / 1000) by ring, Real.exp_neg, ← one_div,
      lt_div_iff₀ (Real.exp_pos _)]
    linarith
  have hhi : Real.exp (-89 / 100) < (7 : ℝ) / 17 := by
    rw [show (-89 : ℝ) / 100 = -(89 / 100) by ring, Real.exp_neg, ← one_div,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith
  exact ⟨hlo.trans (Real.exp_lt_exp.mpr (by linarith)),
    (Real.exp_lt_exp.mpr (by linarith)).trans hhi⟩

private lemma rpow_interval (ω : ℝ) (ha : (567 : ℝ) / 1000 < ω) (hb : ω < 568 / 1000) :
    (28 : ℝ) / 19 < Real.rpow 2 ω ∧ Real.rpow 2 ω < 3 / 2 := by
  have hl1 : (693 : ℝ) / 1000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (694 : ℝ) / 1000 := by linarith [Real.log_two_lt_d9]
  have hm1 : (693 : ℝ) / 1000 * (567 / 1000) < Real.log 2 * ω := by
    calc (693 : ℝ) / 1000 * (567 / 1000) < Real.log 2 * (567 / 1000) := by linarith
      _ < Real.log 2 * ω := mul_lt_mul_of_pos_left ha (by linarith)
  have hm2 : Real.log 2 * ω < (694 : ℝ) / 1000 * (568 / 1000) := by
    calc Real.log 2 * ω < (694 : ℝ) / 1000 * ω := mul_lt_mul_of_pos_right hl2 (by linarith)
      _ < (694 : ℝ) / 1000 * (568 / 1000) := by linarith
  have h1 : (28 : ℝ) / 19 < Real.exp (392 / 1000) := by
    have := exp_lo_five (392 / 1000) (by norm_num)
    norm_num at this
    linarith
  have h2 : Real.exp (395 / 1000) < (3 : ℝ) / 2 := by
    have := exp_hi_five (395 / 1000) (by norm_num) (by norm_num)
    norm_num at this
    linarith
  change (28 : ℝ) / 19 < (2 : ℝ) ^ ω ∧ (2 : ℝ) ^ ω < 3 / 2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨h1.trans (Real.exp_lt_exp.mpr (by linarith)),
    (Real.exp_lt_exp.mpr (by linarith)).trans h2⟩

private lemma farey_den_bound (q : ℚ) (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hdet : b * c - a * d = 1)
    (hlo : (a : ℝ) / (b : ℝ) < (q : ℝ))
    (hhi : (q : ℝ) < (c : ℝ) / (d : ℝ)) : b + d ≤ (q.den : ℤ) := by
  have hqden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Rat.cast_def] at hlo hhi
  have h1 : a * (q.den : ℤ) < q.num * b := by
    exact_mod_cast (div_lt_div_iff₀ hbr hqden).mp hlo
  have h2 : q.num * d < c * (q.den : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hqden hdr).mp hhi
  have h1' : 1 ≤ q.num * b - a * (q.den : ℤ) := by omega
  have h2' : 1 ≤ c * (q.den : ℤ) - q.num * d := by omega
  calc b + d = b * 1 + d * 1 := by ring
    _ ≤ b * (c * (q.den : ℤ) - q.num * d) + d * (q.num * b - a * (q.den : ℤ)) :=
      add_le_add (mul_le_mul_of_nonneg_left h2' hb.le) (mul_le_mul_of_nonneg_left h1' hd.le)
    _ = (b * c - a * d) * (q.den : ℤ) := by ring
    _ = (q.den : ℤ) := by rw [hdet, one_mul]

theorem OMA.solution : OMA.R_mo_363011_R1_H2_R1.H1 := by
  intro ω hω he q _hq10 hq20
  obtain ⟨ha, hb⟩ := omega_bounds ω hω he
  obtain ⟨hx1, hx2⟩ := exp_interval ω ha hb
  obtain ⟨hy1, hy2⟩ := rpow_interval ω ha hb
  have hden : (q.den : ℤ) ≤ 20 := by exact_mod_cast hq20
  constructor
  · intro h
    rw [h] at hx1 hx2
    have hge := farey_den_bound q 2 5 7 17 (by norm_num) (by norm_num) (by norm_num)
      (by simpa using hx1) (by simpa using hx2)
    omega
  · intro h
    rw [h] at hy1 hy2
    have hge := farey_den_bound q 28 19 3 2 (by norm_num) (by norm_num) (by norm_num)
      (by simpa using hy1) (by simpa using hy2)
    omega

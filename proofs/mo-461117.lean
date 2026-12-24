import OMAStatements.S_mo_461117

open OMA.S_mo_461117

namespace OMA.P_mo_461117

open Complex Filter Topology

private lemma q_add_one (z : ℂ) : q (z + 1) = q z := by
  simp only [q, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma q_add_two (z : ℂ) : q (z + 2) = q z := by
  have h : z + 2 = (z + 1) + 1 := by ring
  rw [h, q_add_one, q_add_one]

private lemma weight_pos (k : ℕ) : 0 < weight k := by
  unfold weight
  positivity

private lemma neg_one_cpow_neg_weight_sq (k : ℕ) :
    ((-1 : ℂ) ^ ((-weight k : ℝ) : ℂ)) ^ 2 = -1 := by
  rw [sq, Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0),
    Complex.log_neg_one, ← Complex.exp_add]
  have h : (↑Real.pi * I) * ((-weight k : ℝ) : ℂ) + (↑Real.pi * I) * ((-weight k : ℝ) : ℂ) =
      ↑Real.pi * I + (-2 * (k : ℂ) - 2) * (↑Real.pi * I) := by
    simp only [weight]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  have h2 : (-2 * (k : ℂ) - 2) * (↑Real.pi * I) = ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * ↑Real.pi * I) := by
    push_cast
    ring
  rw [h2, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma neg_one_cpow_neg_weight_ne_one (k : ℕ) :
    (-1 : ℂ) ^ ((-weight k : ℝ) : ℂ) ≠ 1 := by
  intro h
  have hsq := congrArg (· ^ 2) h
  rw [neg_one_cpow_neg_weight_sq, one_pow] at hsq
  norm_num at hsq

private lemma ofReal_mul_cpow {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((t : ℂ) * z) ^ s = (t : ℂ) ^ s * z ^ s := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ht0 hz),
    Complex.cpow_def_of_ne_zero ht0, Complex.cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul ht hz, Complex.ofReal_log ht.le, add_mul, Complex.exp_add]

private lemma ofReal_rpow_mul_ofReal_mul_cpow {t : ℝ} (ht : 0 < t) (w : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ((t ^ w : ℝ) : ℂ) * ((t : ℂ) * z) ^ ((-w : ℝ) : ℂ) = z ^ ((-w : ℝ) : ℂ) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [ofReal_mul_cpow ht hz, ← mul_assoc, Complex.ofReal_cpow ht.le,
    ← Complex.cpow_add _ _ ht0]
  simp

private lemma cpow_neg_weight_ne_zero (z : ℂ) (hz : z ≠ 0) (w : ℝ) :
    z ^ ((-w : ℝ) : ℂ) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hz)

private lemma jacobiSym_self_eq_zero {c : ℤ} (hc : 1 < c) : jacobiSym c c.natAbs = 0 := by
  rw [jacobiSym.eq_zero_iff]
  refine ⟨by omega, ?_⟩
  have hg : c.gcd (c.natAbs : ℤ) = c.natAbs := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Nat.gcd_self]
  rw [hg]
  omega

private lemma jacobiSym_three_mul_eq_zero {c : ℤ} (hc : 1 < c) :
    jacobiSym c (3 * c).natAbs = 0 := by
  rw [jacobiSym.eq_zero_iff]
  refine ⟨by omega, ?_⟩
  have hdvd : c.natAbs ∣ Int.gcd c (3 * c).natAbs := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact Nat.dvd_gcd dvd_rfl (Int.natAbs_dvd_natAbs.mpr ⟨3, by ring⟩)
  intro h1
  rw [h1] at hdvd
  have := Nat.dvd_one.mp hdvd
  omega

private lemma jacobiSym_three_mul_self_eq_zero {d : ℤ} (hd : 1 < d) :
    jacobiSym (3 * d) d.natAbs = 0 := by
  rw [jacobiSym.eq_zero_iff]
  refine ⟨by omega, ?_⟩
  have hdvd : d.natAbs ∣ Int.gcd (3 * d) d.natAbs := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨3, by ring⟩) dvd_rfl
  intro h1
  rw [h1] at hdvd
  have := Nat.dvd_one.mp hdvd
  omega

private lemma norm_add_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma norm_add_mul_I_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    (a : ℂ) + (b : ℂ) * I ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add, Complex.zero_im] at him
  rcases h with ha | hb
  · exact ha hre
  · exact hb him

private lemma rpow_neg_le_of_sq_le {w x y : ℝ} (hw : 0 ≤ w) (hx : 0 < x) (hxy : x ^ 2 ≤ y ^ 2)
    (hy : 0 ≤ y) : y ^ (-w) ≤ x ^ (-w) := by
  have hle : x ≤ y := by nlinarith
  exact Real.rpow_le_rpow_of_nonpos hx hle (neg_nonpos.mpr hw)

private lemma norm_scaled_cpow_le {a b t w : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hw : 0 ≤ w)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    t ^ w * ‖((a : ℂ) + (b : ℂ) * (t : ℂ) * I) ^ ((-w : ℝ) : ℂ)‖ ≤
      ‖((a : ℂ) + (b : ℂ) * I) ^ ((-w : ℝ) : ℂ)‖ := by
  rw [Complex.norm_cpow_real, Complex.norm_cpow_real]
  have h1 : 0 < ‖(a : ℂ) + (b : ℂ) * I‖ := norm_pos_iff.mpr (norm_add_mul_I_ne_zero hab)
  have htw : t ^ w = (t ^ (-w))⁻¹ := by rw [Real.rpow_neg ht0.le, inv_inv]
  rw [htw, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)]
  rw [← Real.mul_rpow h1.le ht0.le]
  refine rpow_neg_le_of_sq_le hw (mul_pos h1 ht0) ?_ (norm_nonneg _)
  rw [mul_pow, norm_add_mul_I, show ((a : ℂ) + (b : ℂ) * (t : ℂ) * I) =
    (a : ℂ) + ((b * t : ℝ) : ℂ) * I by push_cast; ring, norm_add_mul_I]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg b]

private lemma norm_div_scaled_cpow_le {a b c d t w : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hw : 0 ≤ w)
    (hab : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0) :
    t ^ w * ‖(((a : ℂ) + (b : ℂ) * (t : ℂ) * I) / ((c : ℂ) + (d : ℂ) * (t : ℂ) * I)) ^ ((-w : ℝ) : ℂ)‖ ≤
      ‖(((a : ℂ) + (b : ℂ) * I) / ((c : ℂ) + (d : ℂ) * I)) ^ ((-w : ℝ) : ℂ)‖ := by
  rw [Complex.norm_cpow_real, Complex.norm_cpow_real, norm_div, norm_div,
    Real.div_rpow (norm_nonneg _) (norm_nonneg _),
    Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  have hden_t : (‖(c : ℂ) + (d : ℂ) * (t : ℂ) * I‖ ^ (-w))⁻¹ =
      ‖(c : ℂ) + (d : ℂ) * (t : ℂ) * I‖ ^ w := by
    rw [Real.rpow_neg (norm_nonneg _), inv_inv]
  have hden_1 : (‖(c : ℂ) + (d : ℂ) * I‖ ^ (-w))⁻¹ = ‖(c : ℂ) + (d : ℂ) * I‖ ^ w := by
    rw [Real.rpow_neg (norm_nonneg _), inv_inv]
  rw [div_eq_mul_inv, div_eq_mul_inv, hden_t, hden_1]
  have htop_le : t ^ w * ‖(a : ℂ) + (b : ℂ) * (t : ℂ) * I‖ ^ (-w) ≤
      ‖(a : ℂ) + (b : ℂ) * I‖ ^ (-w) := by
    simpa only [Complex.norm_cpow_real] using norm_scaled_cpow_le ht0 ht1 hw hab
  have hbot_le : ‖(c : ℂ) + (d : ℂ) * (t : ℂ) * I‖ ^ w ≤ ‖(c : ℂ) + (d : ℂ) * I‖ ^ w := by
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hw
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      show (c : ℂ) + (d : ℂ) * (t : ℂ) * I =
        (c : ℂ) + ((d * t : ℝ) : ℂ) * I by push_cast; ring, norm_add_mul_I, norm_add_mul_I]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg d]
  have _ := hc
  calc t ^ w * (‖(a : ℂ) + (b : ℂ) * (t : ℂ) * I‖ ^ (-w) * ‖(c : ℂ) + (d : ℂ) * (t : ℂ) * I‖ ^ w)
      = (t ^ w * ‖(a : ℂ) + (b : ℂ) * (t : ℂ) * I‖ ^ (-w)) * ‖(c : ℂ) + (d : ℂ) * (t : ℂ) * I‖ ^ w := by ring
    _ ≤ ‖(a : ℂ) + (b : ℂ) * I‖ ^ (-w) * ‖(c : ℂ) + (d : ℂ) * I‖ ^ w :=
      mul_le_mul htop_le hbot_le (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma tendsto_rpow_mul_cpow_zero {a b w : ℝ} (ha : a ≠ 0) (hw : 0 < w) (m : ℂ) :
    Tendsto (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * (m * ((a : ℂ) + (b : ℂ) * (t : ℂ) * I) ^ ((-w : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ => t ^ w * (‖m‖ * |a| ^ (-w))) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      norm_mul, Complex.norm_cpow_real]
    have hnorm : |a| ≤ ‖(a : ℂ) + (b : ℂ) * (t : ℂ) * I‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [show ((a : ℂ) + (b : ℂ) * (t : ℂ) * I) = (a : ℂ) + ((b * t : ℝ) : ℂ) * I by
        push_cast; ring, norm_add_mul_I]
      linarith [sq_nonneg (b * t)]
    have hle := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ha) hnorm (neg_nonpos.mpr hw.le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
      (Real.rpow_nonneg ht.le _)
  · have h0 : Tendsto (fun t : ℝ => t ^ w) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuousAt_rpow_const (0 : ℝ) w (Or.inr hw.le)).continuousWithinAt.tendsto.trans (by
        rw [Real.zero_rpow hw.ne'])
    simpa using h0.mul_const (‖m‖ * |a| ^ (-w))

private lemma tendsto_rpow_mul_div_cpow_zero {a b c d w : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hw : 0 < w) (m : ℂ) :
    Tendsto (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * (m * (((a : ℂ) + (b : ℂ) * (t : ℂ) * I) /
        ((c : ℂ) + (d : ℂ) * (t : ℂ) * I)) ^ ((-w : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set M : ℝ := (Real.sqrt (c ^ 2 + d ^ 2) / |a|) ^ w
  refine squeeze_zero' (g := fun t : ℝ => t ^ w * (‖m‖ * M)) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact norm_nonneg _
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
      with t ⟨(ht0 : 0 < t), (ht1 : t < 1)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      norm_mul, Complex.norm_cpow_real]
    gcongr
    have htop : |a| ≤ ‖(a : ℂ) + (b : ℂ) * (t : ℂ) * I‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [show (a : ℂ) + (b : ℂ) * (t : ℂ) * I =
        (a : ℂ) + ((b * t : ℝ) : ℂ) * I by push_cast; ring, norm_add_mul_I]
      linarith [sq_nonneg (b * t)]
    have hbot : ‖(c : ℂ) + (d : ℂ) * (t : ℂ) * I‖ ≤ Real.sqrt (c ^ 2 + d ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [show (c : ℂ) + (d : ℂ) * (t : ℂ) * I =
        (c : ℂ) + ((d * t : ℝ) : ℂ) * I by push_cast; ring, norm_add_mul_I]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg d]
    have hden_pos : 0 < ‖(c : ℂ) + (d : ℂ) * (t : ℂ) * I‖ := by
      refine norm_pos_iff.mpr ?_
      rw [show (c : ℂ) + (d : ℂ) * (t : ℂ) * I = (c : ℂ) + ((d * t : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_add_mul_I_ne_zero (Or.inl hc)
    have hdiv : |a| / Real.sqrt (c ^ 2 + d ^ 2) ≤
        ‖((a : ℂ) + (b : ℂ) * (t : ℂ) * I) / ((c : ℂ) + (d : ℂ) * (t : ℂ) * I)‖ := by
      rw [norm_div]
      exact div_le_div₀ (norm_nonneg _) htop hden_pos hbot
    have hpos : 0 < |a| / Real.sqrt (c ^ 2 + d ^ 2) :=
      div_pos (abs_pos.mpr ha) (Real.sqrt_pos.mpr (by positivity))
    calc ‖((a : ℂ) + (b : ℂ) * (t : ℂ) * I) / ((c : ℂ) + (d : ℂ) * (t : ℂ) * I)‖ ^ (-w)
        ≤ (|a| / Real.sqrt (c ^ 2 + d ^ 2)) ^ (-w) :=
          Real.rpow_le_rpow_of_nonpos hpos hdiv (neg_nonpos.mpr hw.le)
      _ = M := by
          rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div]
  · have h0 : Tendsto (fun t : ℝ => t ^ w) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuousAt_rpow_const (0 : ℝ) w (Or.inr hw.le)).continuousWithinAt.tendsto.trans (by
        rw [Real.zero_rpow hw.ne'])
    simpa using h0.mul_const (‖m‖ * M)

private lemma not_atInfinity (u : ℤ → ℤ → ℂ) (k : ℕ) : ¬ AtInfinity u k := by
  rintro ⟨a, ha⟩
  set w : ℝ := weight k
  have hw : 0 < w := weight_pos k
  have hsum_neg1 : Summable (term u k (-1 + I)) := by
    obtain ⟨x, hx, _⟩ := ha (-1 + I) (by simp)
    exact hx.summable
  have hsum_neg3 : Summable (term u k (-3 + I)) := by
    obtain ⟨x, hx, _⟩ := ha (-3 + I) (by simp)
    exact hx.summable
  have heq : ∀ t : ℝ, 0 < t →
      (∑' p : Index, term u k (-1 + (t : ℂ) * I) p) =
      (∑' p : Index, term u k (-3 + (t : ℂ) * I) p) := by
    intro t ht
    obtain ⟨x1, hx1t, hx1q⟩ := ha (-1 + (t : ℂ) * I) (by simp [ht])
    obtain ⟨x2, hx2t, hx2q⟩ := ha (-3 + (t : ℂ) * I) (by simp [ht])
    have hqeq : (-1 + (t : ℂ) * I) = (-3 + (t : ℂ) * I) + 2 := by ring
    rw [hqeq, q_add_two] at hx1q
    rw [hx1t.tsum_eq, hx2t.tsum_eq]
    exact hx1q.unique hx2q
  have hlim1 : Tendsto (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * ∑' p : Index, term u k (-1 + (t : ℂ) * I) p)
      (𝓝[>] 0) (𝓝 (I ^ ((-w : ℝ) : ℂ))) := by
    have hrew : ∀ t : ℝ, 0 < t →
        ((t ^ w : ℝ) : ℂ) * (∑' p : Index, term u k (-1 + (t : ℂ) * I) p) =
        ∑' p : Index, ((t ^ w : ℝ) : ℂ) * term u k (-1 + (t : ℂ) * I) p := by
      intro t _
      exact tsum_mul_left.symm
    refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hrew t ht).symm) ?_
    have htsum_eq : (I ^ ((-w : ℝ) : ℂ)) =
        ∑' p : Index, if p.val = (1, 1) then I ^ ((-w : ℝ) : ℂ) else 0 := by
      have hp1 : (1 : ℤ) > 0 ∧ Odd (1 : ℤ) := ⟨one_pos, odd_one⟩
      rw [tsum_eq_single (⟨(1, 1), hp1⟩ : Index)]
      · simp
      · intro p hp
        simp only [ite_eq_right_iff]
        intro hval
        exfalso
        exact hp (Subtype.ext hval)
    rw [htsum_eq]
    refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] 0)
      (bound := fun p : Index => ‖term u k (-1 + I) p‖) hsum_neg1.norm ?_ ?_
    · intro p
      rcases p with ⟨⟨c, d⟩, hc_pos, hc_odd⟩
      by_cases hdc : d = c
      · subst d
        by_cases hc1 : c = 1
        · subst c
          simp only [↓reduceIte]
          have hm : multiplier u k 1 1 = 1 := by
            simp [multiplier, odd_one]
          have hterm : ∀ t : ℝ, 0 < t →
              ((t ^ w : ℝ) : ℂ) * term u k (-1 + (t : ℂ) * I) ⟨(1, 1), hc_pos, hc_odd⟩ =
              I ^ ((-w : ℝ) : ℂ) := by
            intro t ht
            simp only [term, hm, one_mul, Int.cast_one]
            have hadd : -1 + (t : ℂ) * I + 1 = (t : ℂ) * I := by ring
            rw [hadd]
            exact ofReal_rpow_mul_ofReal_mul_cpow ht w Complex.I_ne_zero
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hterm t ht).symm
        · have hc_gt1 : 1 < c := by omega
          have hm : multiplier u k c c = 0 := by
            simp [multiplier, hc_odd, jacobiSym_self_eq_zero hc_gt1]
          have hne : (c, c) ≠ (1, 1) := by simp [hc1]
          simp only [hne, ↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [term, hm]
      · have hne : (c, d) ≠ (1, 1) := by
          intro h
          have : d = c := by cases h; rfl
          exact hdc this
        simp only [hne, ↓reduceIte]
        have hda : ((d - c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hdc
        have heq_fn : ∀ t : ℝ,
            ((t ^ w : ℝ) : ℂ) * term u k (-1 + (t : ℂ) * I) ⟨(c, d), hc_pos, hc_odd⟩ =
            ((t ^ w : ℝ) : ℂ) * (multiplier u k c d *
              (((d - c : ℤ) : ℝ) + (c : ℝ) * (t : ℂ) * I) ^ ((-w : ℝ) : ℂ)) := by
          intro t; simp only [term]; dsimp only [w]; congr 2; push_cast; ring
        simp_rw [heq_fn]
        exact tendsto_rpow_mul_cpow_zero (b := (c : ℝ)) hda hw (multiplier u k c d)
    · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
        with t ⟨(ht0 : 0 < t), (ht1 : t < 1)⟩ ⟨⟨c, d⟩, hc_pos, hc_odd⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      simp only [term, norm_mul]
      rw [← mul_assoc, mul_comm (t ^ w), mul_assoc]
      gcongr
      have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc_pos.ne'
      have h1 : (c : ℂ) * (-1 + (t : ℂ) * I) + (d : ℂ) =
          (((d - c : ℤ) : ℝ) : ℂ) + (c : ℝ) * (t : ℂ) * I := by push_cast; ring
      have h2 : (c : ℂ) * (-1 + I) + (d : ℂ) =
          (((d - c : ℤ) : ℝ) : ℂ) + (c : ℝ) * I := by push_cast; ring
      rw [h1, h2]
      exact norm_scaled_cpow_le ht0 ht1.le hw.le (Or.inr hc0)
  have hlim2 : Tendsto (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * ∑' p : Index, term u k (-3 + (t : ℂ) * I) p)
      (𝓝[>] 0) (𝓝 ((-1 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ))) := by
    have hrew : ∀ t : ℝ, 0 < t →
        ((t ^ w : ℝ) : ℂ) * (∑' p : Index, term u k (-3 + (t : ℂ) * I) p) =
        ∑' p : Index, ((t ^ w : ℝ) : ℂ) * term u k (-3 + (t : ℂ) * I) p := by
      intro t _
      exact tsum_mul_left.symm
    refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hrew t ht).symm) ?_
    have htsum_eq : ((-1 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ)) =
        ∑' p : Index, if p.val = (1, 3) then (-1 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ) else 0 := by
      have hp3 : (1 : ℤ) > 0 ∧ Odd (1 : ℤ) := ⟨one_pos, odd_one⟩
      rw [tsum_eq_single (⟨(1, 3), hp3⟩ : Index)]
      · simp
      · intro p hp
        simp only [ite_eq_right_iff]
        intro hval
        exfalso
        exact hp (Subtype.ext hval)
    rw [htsum_eq]
    refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] 0)
      (bound := fun p : Index => ‖term u k (-3 + I) p‖) hsum_neg3.norm ?_ ?_
    · intro p
      rcases p with ⟨⟨c, d⟩, hc_pos, hc_odd⟩
      by_cases hdc : d = 3 * c
      · subst d
        by_cases hc1 : c = 1
        · subst c
          simp only [mul_one, ↓reduceIte]
          have hodd3 : Odd (3 : ℤ) := ⟨1, by norm_num⟩
          have hj1 : jacobiSym 1 (3 : ℤ).natAbs = 1 := by simp
          have hj2 : jacobiSym (-4) 3 = -1 := by norm_num
          have hm : multiplier u k 1 3 = (-1 : ℂ) ^ ((-w : ℝ) : ℂ) := by
            simp [multiplier, hodd3, hj1, hj2, w]
          have hterm : ∀ t : ℝ, 0 < t →
              ((t ^ w : ℝ) : ℂ) * term u k (-3 + (t : ℂ) * I) ⟨(1, 3), hc_pos, hc_odd⟩ =
              (-1 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ) := by
            intro t ht
            simp only [term, hm, one_mul, Int.cast_one, Int.cast_ofNat]
            have hadd : -3 + (t : ℂ) * I + 3 = (t : ℂ) * I := by ring
            rw [hadd, mul_left_comm, ofReal_rpow_mul_ofReal_mul_cpow ht w Complex.I_ne_zero]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hterm t ht).symm
        · have hc_gt1 : 1 < c := by omega
          have hodd3c : Odd (3 * c) := ⟨3 * (c / 2) + 1, by
            rcases hc_odd with ⟨m, hm⟩; omega⟩
          have hm : multiplier u k c (3 * c) = 0 := by
            simp [multiplier, hodd3c, jacobiSym_three_mul_eq_zero hc_gt1]
          have hne : (c, 3 * c) ≠ (1, 3) := by simp [hc1]
          simp only [hne, ↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [term, hm]
      · have hne : (c, d) ≠ (1, 3) := by
          intro h
          have : d = 3 * c := by cases h; rfl
          exact hdc this
        simp only [hne, ↓reduceIte]
        have hda : ((d - 3 * c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hdc
        have heq_fn : ∀ t : ℝ,
            ((t ^ w : ℝ) : ℂ) * term u k (-3 + (t : ℂ) * I) ⟨(c, d), hc_pos, hc_odd⟩ =
            ((t ^ w : ℝ) : ℂ) * (multiplier u k c d *
              (((d - 3 * c : ℤ) : ℝ) + (c : ℝ) * (t : ℂ) * I) ^ ((-w : ℝ) : ℂ)) := by
          intro t; simp only [term]; dsimp only [w]; congr 2; push_cast; ring
        simp_rw [heq_fn]
        exact tendsto_rpow_mul_cpow_zero (b := (c : ℝ)) hda hw (multiplier u k c d)
    · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
        with t ⟨(ht0 : 0 < t), (ht1 : t < 1)⟩ ⟨⟨c, d⟩, hc_pos, hc_odd⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      simp only [term, norm_mul]
      rw [← mul_assoc, mul_comm (t ^ w), mul_assoc]
      gcongr
      have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc_pos.ne'
      have h1 : (c : ℂ) * (-3 + (t : ℂ) * I) + (d : ℂ) =
          (((d - 3 * c : ℤ) : ℝ) : ℂ) + (c : ℝ) * (t : ℂ) * I := by push_cast; ring
      have h2 : (c : ℂ) * (-3 + I) + (d : ℂ) =
          (((d - 3 * c : ℤ) : ℝ) : ℂ) + (c : ℝ) * I := by push_cast; ring
      rw [h1, h2]
      exact norm_scaled_cpow_le ht0 ht1.le hw.le (Or.inr hc0)
  have hlim1' : Tendsto (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * ∑' p : Index, term u k (-3 + (t : ℂ) * I) p)
      (𝓝[>] 0) (𝓝 (I ^ ((-w : ℝ) : ℂ))) := by
    refine hlim1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [heq t ht]
  have heq_lim : I ^ ((-w : ℝ) : ℂ) = (-1 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ) :=
    tendsto_nhds_unique hlim1' hlim2
  have hI0 : I ^ ((-w : ℝ) : ℂ) ≠ 0 := cpow_neg_weight_ne_zero I Complex.I_ne_zero w
  have h1 : (1 : ℂ) = (-1 : ℂ) ^ ((-w : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hI0
    simpa using heq_lim
  exact neg_one_cpow_neg_weight_ne_one k h1.symm

private lemma tendsto_cpow_neg_quarter (w : ℝ) :
    Tendsto (fun t : ℝ => (-1 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((4 : ℂ) ^ (w : ℂ) * (-1 : ℂ) ^ ((-w : ℝ) : ℂ))) := by
  have hlim_arg : Tendsto (fun t : ℝ => Complex.arg (-1 / 4 + (t : ℂ) * I)) (𝓝[>] 0) (𝓝 Real.pi) := by
    have heq : ∀ t : ℝ, 0 < t →
        Complex.arg (-1 / 4 + (t : ℂ) * I) = Complex.arg (1 / 4 - (t : ℂ) * I) + Real.pi := by
      intro t ht
      have hneg : -1 / 4 + (t : ℂ) * I = -(1 / 4 - (t : ℂ) * I) := by ring
      rw [hneg, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp [ht])]
    refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (heq t ht).symm) ?_
    have hcont : ContinuousAt Complex.arg (1 / 4 : ℂ) :=
      Complex.continuousAt_arg (Or.inl (by norm_num))
    have htend : Tendsto (fun t : ℝ => (1 / 4 : ℂ) - (t : ℂ) * I) (𝓝[>] 0) (𝓝 (1 / 4 : ℂ)) := by
      have h0 : Tendsto (fun t : ℝ => (1 / 4 : ℂ) - (t : ℂ) * I) (𝓝 (0 : ℝ)) (𝓝 ((1 / 4 : ℂ) - (0 : ℂ) * I)) :=
        Continuous.continuousAt (by fun_prop) |>.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have harg14 : Complex.arg (4⁻¹ : ℂ) = 0 := by
      rw [show (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
    simpa [harg14] using (hcont.tendsto.comp htend).add_const Real.pi
  have hlim_norm : Tendsto (fun t : ℝ => ‖-1 / 4 + (t : ℂ) * I‖) (𝓝[>] 0) (𝓝 (1 / 4 : ℝ)) := by
    have h0 : Tendsto (fun t : ℝ => ‖-1 / 4 + (t : ℂ) * I‖) (𝓝 (0 : ℝ)) (𝓝 ‖(-1 / 4 : ℂ) + (0 : ℂ) * I‖) :=
      (Continuous.continuousAt (by fun_prop)).tendsto
    simpa [show ‖(-1 / 4 : ℂ)‖ = 1 / 4 by norm_num] using h0.mono_left nhdsWithin_le_nhds
  have hlim_log : Tendsto (fun t : ℝ => Complex.log (-1 / 4 + (t : ℂ) * I))
      (𝓝[>] 0) (𝓝 (((Real.log (1 / 4) : ℝ) : ℂ) + (Real.pi : ℂ) * I)) := by
    have heq : ∀ t : ℝ, 0 < t →
        Complex.log (-1 / 4 + (t : ℂ) * I) =
        ((Real.log ‖-1 / 4 + (t : ℂ) * I‖ : ℝ) : ℂ) + (Complex.arg (-1 / 4 + (t : ℂ) * I) : ℂ) * I := by
      intro t _
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im]
    refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (heq t ht).symm) ?_
    have hl1 : Tendsto (fun t : ℝ => ((Real.log ‖-1 / 4 + (t : ℂ) * I‖ : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((Real.log (1 / 4) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_log (by norm_num)).tendsto.comp hlim_norm)
    have hl2 : Tendsto (fun t : ℝ => (Complex.arg (-1 / 4 + (t : ℂ) * I) : ℂ) * I)
        (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_arg).mul_const I
    exact hl1.add hl2
  have hlim_cpow : Tendsto (fun t : ℝ => Complex.exp (Complex.log (-1 / 4 + (t : ℂ) * I) * ((-w : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.exp ((((Real.log (1 / 4) : ℝ) : ℂ) + (Real.pi : ℂ) * I) * ((-w : ℝ) : ℂ)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp (hlim_log.mul_const _)
  have heq_cpow : ∀ t : ℝ, 0 < t →
      (-1 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) =
      Complex.exp (Complex.log (-1 / 4 + (t : ℂ) * I) * ((-w : ℝ) : ℂ)) := by
    intro t ht
    exact Complex.cpow_def_of_ne_zero (by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      linarith) _
  have htarget : Complex.exp ((((Real.log (1 / 4) : ℝ) : ℂ) + (Real.pi : ℂ) * I) * ((-w : ℝ) : ℂ)) =
      (4 : ℂ) ^ (w : ℂ) * (-1 : ℂ) ^ ((-w : ℝ) : ℂ) := by
    rw [add_mul, Complex.exp_add, ← Complex.log_neg_one,
      ← Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0)]
    congr 1
    rw [one_div, Real.log_inv, Complex.ofReal_neg, Complex.ofReal_neg, neg_mul_neg,
      show (↑(Real.log 4) : ℂ) = Complex.log (4 : ℂ) by
        symm
        rw [← Complex.ofReal_ofNat 4, Complex.ofReal_log (by norm_num)],
      ← Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0)]
  rw [htarget] at hlim_cpow
  exact hlim_cpow.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (heq_cpow t ht).symm)

private lemma tendsto_cpow_three_quarters (w : ℝ) :
    Tendsto (fun t : ℝ => (3 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((4 / 3 : ℂ) ^ (w : ℂ))) := by
  have hcont : ContinuousAt (fun z : ℂ => z ^ ((-w : ℝ) : ℂ)) (3 / 4 : ℂ) :=
    continuousAt_cpow_const (Or.inl (by norm_num))
  have htend : Tendsto (fun t : ℝ => (3 / 4 : ℂ) + (t : ℂ) * I) (𝓝[>] 0) (𝓝 (3 / 4 : ℂ)) := by
    have h0 : Tendsto (fun t : ℝ => (3 / 4 : ℂ) + (t : ℂ) * I) (𝓝 (0 : ℝ)) (𝓝 ((3 / 4 : ℂ) + (0 : ℂ) * I)) :=
      (Continuous.continuousAt (by fun_prop)).tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hval : (3 / 4 : ℂ) ^ ((-w : ℝ) : ℂ) = (4 / 3 : ℂ) ^ (w : ℂ) := by
    have harg : Complex.arg (4 / 3 : ℂ) = 0 := by
      rw [show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
    rw [show (3 / 4 : ℂ) = (4 / 3 : ℂ)⁻¹ by norm_num,
      Complex.inv_cpow _ _ (by rw [harg]; exact Real.pi_ne_zero.symm),
      Complex.ofReal_neg, Complex.cpow_neg, inv_inv]
  have hres := hcont.tendsto.comp htend
  rwa [hval] at hres

private lemma not_atZero (u : ℤ → ℤ → ℂ) (k : ℕ) : ¬ AtZero u k := by
  rintro ⟨b, hb⟩
  set w : ℝ := weight k
  have hw : 0 < w := weight_pos k
  have hsum_neg14 : Summable (term u k (-1 / (4 * (-1 / 4 + I)))) := by
    obtain ⟨y, hy, _⟩ := hb (-1 / 4 + I) (by simp)
    exact hy.summable
  have hsum_34 : Summable (term u k (-1 / (4 * (3 / 4 + I)))) := by
    obtain ⟨y, hy, _⟩ := hb (3 / 4 + I) (by simp)
    exact hy.summable
  have heq : ∀ t : ℝ, 0 < t →
      (-1 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
        (∑' p : Index, term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) p) =
      (3 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
        (∑' p : Index, term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) p) := by
    intro t ht
    obtain ⟨y1, hy1t, hy1q⟩ := hb (-1 / 4 + (t : ℂ) * I) (by simp [ht])
    obtain ⟨y2, hy2t, hy2q⟩ := hb (3 / 4 + (t : ℂ) * I) (by simp [ht])
    have hqeq : (-1 / 4 + (t : ℂ) * I) + 1 = 3 / 4 + (t : ℂ) * I := by ring
    rw [← hqeq, q_add_one] at hy2q
    have hg := hy1q.unique hy2q
    have hpre0 : (-1 : ℂ) ^ (-(k : ℤ)) * I ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ (by norm_num)) Complex.I_ne_zero
    have hg' := mul_left_cancel₀ hpre0 (by simpa [mul_assoc, w] using hg)
    rw [hqeq] at hg'
    rw [hy1t.tsum_eq, hy2t.tsum_eq]
    simpa [w] using hg'
  have hrew_neg14 : ∀ (c d : ℤ) (t : ℝ),
      (c : ℂ) * (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) + (d : ℂ) =
      (((c + d : ℤ) : ℝ) + (-4 * d : ℝ) * (t : ℂ) * I) / ((1 : ℝ) + (-4 : ℝ) * (t : ℂ) * I) := by
    intro c d t
    have hden : ((1 : ℝ) : ℂ) + (-4 : ℝ) * (t : ℂ) * I ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0; simp at hre
    have h4 : 4 * (-1 / 4 + (t : ℂ) * I) = -(((1 : ℝ) : ℂ) + (-4 : ℝ) * (t : ℂ) * I) := by
      push_cast; ring
    rw [h4]; field_simp [hden]; push_cast; ring
  have hrew_34 : ∀ (c d : ℤ) (t : ℝ),
      (c : ℂ) * (-1 / (4 * (3 / 4 + (t : ℂ) * I))) + (d : ℂ) =
      (((3 * d - c : ℤ) : ℝ) + (4 * d : ℝ) * (t : ℂ) * I) / ((3 : ℝ) + (4 : ℝ) * (t : ℂ) * I) := by
    intro c d t
    have hden : ((3 : ℝ) : ℂ) + (4 : ℝ) * (t : ℂ) * I ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0; simp at hre
    have h4 : 4 * (3 / 4 + (t : ℂ) * I) = ((3 : ℝ) : ℂ) + (4 : ℝ) * (t : ℂ) * I := by
      push_cast; ring
    rw [h4]; field_simp [hden]; push_cast; ring
  -- Limit of y(-1/4 + I*t) * t^w
  have hlim_y1 : Tendsto
      (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * ∑' p : Index, term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) p)
      (𝓝[>] 0) (𝓝 ((-1 : ℂ) ^ ((-w : ℝ) : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ))) := by
    have hrew : ∀ t : ℝ, 0 < t →
        ((t ^ w : ℝ) : ℂ) * (∑' p : Index, term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) p) =
        ∑' p : Index, ((t ^ w : ℝ) : ℂ) * term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) p := by
      intro t _; exact tsum_mul_left.symm
    refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hrew t ht).symm) ?_
    have htsum_eq : ((-1 : ℂ) ^ ((-w : ℝ) : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ)) =
        ∑' p : Index, if p.val = (1, -1) then
          (-1 : ℂ) ^ ((-w : ℝ) : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ) else 0 := by
      have hp1 : (1 : ℤ) > 0 ∧ Odd (1 : ℤ) := ⟨one_pos, odd_one⟩
      rw [tsum_eq_single (⟨(1, -1), hp1⟩ : Index)]
      · simp
      · intro p hp
        simp only [ite_eq_right_iff]
        intro hval; exfalso; exact hp (Subtype.ext hval)
    rw [htsum_eq]
    refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] 0)
      (bound := fun p : Index => ‖term u k (-1 / (4 * (-1 / 4 + I))) p‖) hsum_neg14.norm ?_ ?_
    · intro p
      rcases p with ⟨⟨c, d⟩, hc_pos, hc_odd⟩
      by_cases hcd : c + d = 0
      · have hd : d = -c := by omega
        subst hd
        by_cases hc1 : c = 1
        · subst hc1
          simp only [↓reduceIte]
          have hodd_neg1 : Odd (-1 : ℤ) := odd_one.neg
          have hm : multiplier u k 1 (-1) = (-1 : ℂ) ^ ((-w : ℝ) : ℂ) := by
            simp [multiplier, hodd_neg1, w]
          have hterm : ∀ t : ℝ, 0 < t →
              ((t ^ w : ℝ) : ℂ) * term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) ⟨(1, -1), hc_pos, hc_odd⟩ =
              (-1 : ℂ) ^ ((-w : ℝ) : ℂ) * ((4 * I) / (1 - 4 * (t : ℂ) * I)) ^ ((-w : ℝ) : ℂ) := by
            intro t ht
            simp only [term, hm, Int.cast_one, Int.cast_neg, one_mul]
            have h14 : -1 / (4 * (-1 / 4 + (t : ℂ) * I)) + -1 =
                (t : ℂ) * ((4 * I) / (1 - 4 * (t : ℂ) * I)) := by
              have hden : 1 - 4 * (t : ℂ) * I ≠ 0 := by
                intro h0; have hre := congrArg Complex.re h0; simp at hre
              have h4 : 4 * (-1 / 4 + (t : ℂ) * I) = -(1 - 4 * (t : ℂ) * I) := by ring
              rw [h4]; field_simp [hden]; ring
            have hne0 : (4 * I) / (1 - 4 * (t : ℂ) * I) ≠ 0 := by
              refine div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
              intro h0; have hre := congrArg Complex.re h0; simp at hre
            rw [h14, mul_left_comm, ofReal_rpow_mul_ofReal_mul_cpow ht w hne0]
          refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hterm t ht).symm) ?_
          have hcont : ContinuousAt (fun z : ℂ => z ^ ((-w : ℝ) : ℂ)) (4 * I) :=
            continuousAt_cpow_const (Or.inr (by simp))
          have htend : Tendsto (fun t : ℝ => (4 * I) / (1 - 4 * (t : ℂ) * I)) (𝓝[>] 0) (𝓝 (4 * I)) := by
            have h0 : Tendsto (fun t : ℝ => (4 * I) / (1 - 4 * (t : ℂ) * I)) (𝓝 (0 : ℝ))
                (𝓝 ((4 * I) / (1 - 4 * (0 : ℂ) * I))) :=
              (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)).tendsto
            simpa using h0.mono_left nhdsWithin_le_nhds
          have hmul_val : (4 * I) ^ ((-w : ℝ) : ℂ) = (4 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ) :=
            ofReal_mul_cpow (by norm_num) Complex.I_ne_zero _
          have hres := (hcont.tendsto.comp htend).const_mul ((-1 : ℂ) ^ ((-w : ℝ) : ℂ))
          rwa [hmul_val, ← mul_assoc] at hres
        · have hc_gt1 : 1 < c := by omega
          have hodd_neg : Odd (-c) := hc_odd.neg
          have hnat : (-c).natAbs = c.natAbs := Int.natAbs_neg c
          have hm : multiplier u k c (-c) = 0 := by
            simp [multiplier, hodd_neg, hnat, jacobiSym_self_eq_zero hc_gt1]
          have hne : (c, -c) ≠ (1, -1) := by simp [hc1]
          simp only [hne, ↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [term, hm]
      · have hne : (c, d) ≠ (1, -1) := by
          intro h; have : c + d = 0 := by cases h; norm_num
          exact hcd this
        simp only [hne, ↓reduceIte]
        have hcd_ne : ((c + d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hcd
        have heq_fn : ∀ t : ℝ,
            ((t ^ w : ℝ) : ℂ) * term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) ⟨(c, d), hc_pos, hc_odd⟩ =
            ((t ^ w : ℝ) : ℂ) * (multiplier u k c d *
              ((((c + d : ℤ) : ℝ) + (-4 * d : ℝ) * (t : ℂ) * I) /
                ((1 : ℝ) + (-4 : ℝ) * (t : ℂ) * I)) ^ ((-w : ℝ) : ℂ)) := by
          intro t; simp only [term, hrew_neg14]; rfl
        simp_rw [heq_fn]
        exact tendsto_rpow_mul_div_cpow_zero hcd_ne one_ne_zero hw (multiplier u k c d)
    · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
        with t ⟨(ht0 : 0 < t), (ht1 : t < 1)⟩ ⟨⟨c, d⟩, hc_pos, hc_odd⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      simp only [term, norm_mul]
      rw [← mul_assoc, mul_comm (t ^ w), mul_assoc]
      gcongr
      have hcd_ne : ((c + d : ℤ) : ℝ) ≠ 0 ∨ (-4 * d : ℝ) ≠ 0 := by
        by_cases h : c + d = 0
        · right; have hd0 : d ≠ 0 := by omega
          exact mul_ne_zero (by norm_num) (by exact_mod_cast hd0)
        · left; exact_mod_cast h
      have hs : ∀ x : ℂ, x * ((1 : ℝ) : ℂ) = x := fun x => by simp
      rw [hrew_neg14 c d t, show (-1 / 4 + I : ℂ) = -1 / 4 + ((1 : ℝ) : ℂ) * I by simp,
        hrew_neg14 c d 1, hs, hs]
      exact norm_div_scaled_cpow_le ht0 ht1.le hw.le hcd_ne one_ne_zero
  -- Limit of y(3/4 + I*t) * t^w
  have hlim_y2 : Tendsto
      (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * ∑' p : Index, term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) p)
      (𝓝[>] 0) (𝓝 ((4 / 3 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ))) := by
    have hrew : ∀ t : ℝ, 0 < t →
        ((t ^ w : ℝ) : ℂ) * (∑' p : Index, term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) p) =
        ∑' p : Index, ((t ^ w : ℝ) : ℂ) * term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) p := by
      intro t _; exact tsum_mul_left.symm
    refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hrew t ht).symm) ?_
    have htsum_eq : ((4 / 3 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ)) =
        ∑' p : Index, if p.val = (3, 1) then
          (4 / 3 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ) else 0 := by
      have hp3 : (3 : ℤ) > 0 ∧ Odd (3 : ℤ) := ⟨by norm_num, ⟨1, by norm_num⟩⟩
      rw [tsum_eq_single (⟨(3, 1), hp3⟩ : Index)]
      · simp
      · intro p hp
        simp only [ite_eq_right_iff]
        intro hval; exfalso; exact hp (Subtype.ext hval)
    rw [htsum_eq]
    refine tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] 0)
      (bound := fun p : Index => ‖term u k (-1 / (4 * (3 / 4 + I))) p‖) hsum_34.norm ?_ ?_
    · intro p
      rcases p with ⟨⟨c, d⟩, hc_pos, hc_odd⟩
      by_cases hcd : c = 3 * d
      · subst hcd
        have hd_odd : Odd d := by
          rcases hc_odd with ⟨m, hm⟩
          refine ⟨m - d, by omega⟩
        by_cases hd1 : d = 1
        · subst hd1
          simp only [mul_one, ↓reduceIte]
          have hm : multiplier u k 3 1 = 1 := by
            simp [multiplier, odd_one]
          have hterm : ∀ t : ℝ, 0 < t →
              ((t ^ w : ℝ) : ℂ) * term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) ⟨(3, 1), hc_pos, hc_odd⟩ =
              ((4 * I) / (3 + 4 * (t : ℂ) * I)) ^ ((-w : ℝ) : ℂ) := by
            intro t ht
            simp only [term, hm, one_mul, Int.cast_ofNat, Int.cast_one]
            have h34 : 3 * (-1 / (4 * (3 / 4 + (t : ℂ) * I))) + 1 =
                (t : ℂ) * ((4 * I) / (3 + 4 * (t : ℂ) * I)) := by
              have hden : 3 + 4 * (t : ℂ) * I ≠ 0 := by
                intro h0; have hre := congrArg Complex.re h0; simp at hre
              have h4 : 4 * (3 / 4 + (t : ℂ) * I) = 3 + 4 * (t : ℂ) * I := by ring
              rw [h4]; field_simp [hden]; ring
            have hne0 : (4 * I) / (3 + 4 * (t : ℂ) * I) ≠ 0 := by
              refine div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
              intro h0; have hre := congrArg Complex.re h0; simp at hre
            rw [h34]
            exact ofReal_rpow_mul_ofReal_mul_cpow ht w hne0
          refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hterm t ht).symm) ?_
          have hcont : ContinuousAt (fun z : ℂ => z ^ ((-w : ℝ) : ℂ)) ((4 / 3 : ℂ) * I) :=
            continuousAt_cpow_const (Or.inr (by simp))
          have htend : Tendsto (fun t : ℝ => (4 * I) / (3 + 4 * (t : ℂ) * I)) (𝓝[>] 0) (𝓝 ((4 / 3 : ℂ) * I)) := by
            have h0 : Tendsto (fun t : ℝ => (4 * I) / (3 + 4 * (t : ℂ) * I)) (𝓝 (0 : ℝ))
                (𝓝 ((4 * I) / (3 + 4 * (0 : ℂ) * I))) :=
              (ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)).tendsto
            simpa [div_mul_eq_mul_div] using h0.mono_left nhdsWithin_le_nhds
          have hmul_val : ((4 / 3 : ℂ) * I) ^ ((-w : ℝ) : ℂ) =
              (4 / 3 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ) := by
            simpa using ofReal_mul_cpow (by norm_num : (0 : ℝ) < 4 / 3) Complex.I_ne_zero ((-w : ℝ) : ℂ)
          have hres := hcont.tendsto.comp htend
          rwa [hmul_val] at hres
        · have hd_gt1 : 1 < d := by omega
          have hm : multiplier u k (3 * d) d = 0 := by
            simp [multiplier, hd_odd, jacobiSym_three_mul_self_eq_zero hd_gt1]
          have hne : (3 * d, d) ≠ (3, 1) := by simp [hd1]
          simp only [hne, ↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [term, hm]
      · have hne : (c, d) ≠ (3, 1) := by
          intro h; have : c = 3 * d := by cases h; norm_num
          exact hcd this
        simp only [hne, ↓reduceIte]
        have hcd_ne : ((3 * d - c : ℤ) : ℝ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr (Ne.symm hcd)
        have heq_fn : ∀ t : ℝ,
            ((t ^ w : ℝ) : ℂ) * term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) ⟨(c, d), hc_pos, hc_odd⟩ =
            ((t ^ w : ℝ) : ℂ) * (multiplier u k c d *
              ((((3 * d - c : ℤ) : ℝ) + (4 * d : ℝ) * (t : ℂ) * I) /
                ((3 : ℝ) + (4 : ℝ) * (t : ℂ) * I)) ^ ((-w : ℝ) : ℂ)) := by
          intro t; simp only [term, hrew_34]; rfl
        simp_rw [heq_fn]
        exact tendsto_rpow_mul_div_cpow_zero hcd_ne (by norm_num) hw (multiplier u k c d)
    · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))]
        with t ⟨(ht0 : 0 < t), (ht1 : t < 1)⟩ ⟨⟨c, d⟩, hc_pos, hc_odd⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      simp only [term, norm_mul]
      rw [← mul_assoc, mul_comm (t ^ w), mul_assoc]
      gcongr
      have hcd_ne : ((3 * d - c : ℤ) : ℝ) ≠ 0 ∨ (4 * d : ℝ) ≠ 0 := by
        by_cases h : 3 * d - c = 0
        · right; have hd0 : d ≠ 0 := by omega
          exact mul_ne_zero (by norm_num) (by exact_mod_cast hd0)
        · left; exact_mod_cast h
      have hs : ∀ x : ℂ, x * ((1 : ℝ) : ℂ) = x := fun x => by simp
      rw [hrew_34 c d t, show (3 / 4 + I : ℂ) = 3 / 4 + ((1 : ℝ) : ℂ) * I by simp,
        hrew_34 c d 1, hs, hs]
      exact norm_div_scaled_cpow_le ht0 ht1.le hw.le hcd_ne (by norm_num)
  have hlim1 : Tendsto (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * ((-1 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
      ∑' p : Index, term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) p))
      (𝓝[>] 0) (𝓝 (((4 : ℂ) ^ (w : ℂ) * (-1 : ℂ) ^ ((-w : ℝ) : ℂ)) *
        ((-1 : ℂ) ^ ((-w : ℝ) : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ)))) := by
    have heq_mul : ∀ t : ℝ,
        ((t ^ w : ℝ) : ℂ) * ((-1 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
          ∑' p : Index, term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) p) =
        (-1 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
          (((t ^ w : ℝ) : ℂ) * ∑' p : Index, term u k (-1 / (4 * (-1 / 4 + (t : ℂ) * I))) p) := by
      intro t; ring
    simp_rw [heq_mul]
    exact (tendsto_cpow_neg_quarter w).mul hlim_y1
  have hlim2 : Tendsto (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * ((3 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
      ∑' p : Index, term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) p))
      (𝓝[>] 0) (𝓝 ((4 / 3 : ℂ) ^ (w : ℂ) * ((4 / 3 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ)))) := by
    have heq_mul : ∀ t : ℝ,
        ((t ^ w : ℝ) : ℂ) * ((3 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
          ∑' p : Index, term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) p) =
        (3 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
          (((t ^ w : ℝ) : ℂ) * ∑' p : Index, term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) p) := by
      intro t; ring
    simp_rw [heq_mul]
    exact (tendsto_cpow_three_quarters w).mul hlim_y2
  have hlim1' : Tendsto (fun t : ℝ => ((t ^ w : ℝ) : ℂ) * ((3 / 4 + (t : ℂ) * I) ^ ((-w : ℝ) : ℂ) *
      ∑' p : Index, term u k (-1 / (4 * (3 / 4 + (t : ℂ) * I))) p))
      (𝓝[>] 0) (𝓝 (((4 : ℂ) ^ (w : ℂ) * (-1 : ℂ) ^ ((-w : ℝ) : ℂ)) *
        ((-1 : ℂ) ^ ((-w : ℝ) : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ)))) := by
    refine hlim1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [heq t ht]
  have heq_lim := tendsto_nhds_unique hlim1' hlim2
  have h4pow : (4 : ℂ) ^ (w : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num)]
    simp
  have h43pow : (4 / 3 : ℂ) ^ (w : ℂ) * (4 / 3 : ℂ) ^ ((-w : ℝ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num)]
    simp
  have hlhs : ((4 : ℂ) ^ (w : ℂ) * (-1 : ℂ) ^ ((-w : ℝ) : ℂ)) *
      ((-1 : ℂ) ^ ((-w : ℝ) : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ)) =
      -(I ^ ((-w : ℝ) : ℂ)) := by
    calc ((4 : ℂ) ^ (w : ℂ) * (-1 : ℂ) ^ ((-w : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ ((-w : ℝ) : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ))
        = ((4 : ℂ) ^ (w : ℂ) * (4 : ℂ) ^ ((-w : ℝ) : ℂ)) *
          (((-1 : ℂ) ^ ((-w : ℝ) : ℂ)) ^ 2) * I ^ ((-w : ℝ) : ℂ) := by ring
      _ = 1 * (-1) * I ^ ((-w : ℝ) : ℂ) := by rw [h4pow, neg_one_cpow_neg_weight_sq]
      _ = -(I ^ ((-w : ℝ) : ℂ)) := by ring
  have hrhs : (4 / 3 : ℂ) ^ (w : ℂ) * ((4 / 3 : ℂ) ^ ((-w : ℝ) : ℂ) * I ^ ((-w : ℝ) : ℂ)) =
      I ^ ((-w : ℝ) : ℂ) := by
    rw [← mul_assoc, h43pow, one_mul]
  rw [hlhs, hrhs] at heq_lim
  have hI0 : I ^ ((-w : ℝ) : ℂ) ≠ 0 := cpow_neg_weight_ne_zero I Complex.I_ne_zero w
  have hcontra : (-1 : ℂ) = 1 := by
    apply mul_right_cancel₀ hI0
    simpa using heq_lim
  norm_num at hcontra

end OMA.P_mo_461117

theorem OMA.solution : type_of% @OMA.S_mo_461117.main := by
  intro k _ u
  refine ⟨?_, OMA.P_mo_461117.not_atInfinity u k, OMA.P_mo_461117.not_atZero u k⟩
  rintro ⟨⟨c, d⟩, _, hc_odd⟩ h4
  obtain ⟨m, hm⟩ := h4
  have heven : Even c := ⟨2 * m, by linarith⟩
  exact Int.not_odd_iff_even.mpr heven hc_odd

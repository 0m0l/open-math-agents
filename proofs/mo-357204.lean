import OMAStatements.S_mo_357204

open OMA.S_mo_357204

namespace OMA.P_mo_357204

open Filter Topology

lemma rayOrder_re (r θ : ℝ) : (rayOrder r θ).re = r * Real.cos θ := by
  unfold rayOrder
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma rayOrder_im (r θ : ℝ) : (rayOrder r θ).im = r * Real.sin θ := by
  unfold rayOrder
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma rayOrder_eq_mk (r θ : ℝ) :
    rayOrder r θ = (⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ) := by
  apply Complex.ext
  · exact rayOrder_re r θ
  · exact rayOrder_im r θ

lemma neg_rayOrder_eq_mk (r θ : ℝ) :
    -rayOrder r θ = (⟨(-Real.cos θ) * r, (-Real.sin θ) * r⟩ : ℂ) := by
  apply Complex.ext
  · simp [rayOrder_re]; ring
  · simp [rayOrder_im]; ring

lemma norm_rayOrder {r θ : ℝ} (hr : 0 ≤ r) : ‖rayOrder r θ‖ = r := by
  unfold rayOrder
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

lemma rayOrder_ne_zero {r θ : ℝ} (hr : 0 < r) : rayOrder r θ ≠ 0 := by
  intro h
  have h1 := norm_rayOrder (θ := θ) hr.le
  rw [h, norm_zero] at h1
  linarith

lemma Gamma_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : Complex.Gamma s ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro m hm
  apply hs
  rw [hm]
  simp

lemma Gamma_add_nat_add_one {ν : ℂ} (hν : ν.im ≠ 0) (m : ℕ) :
    Complex.Gamma (ν + m + 1) =
      Complex.Gamma (ν + 1) * ∏ k ∈ Finset.range m, (ν + 1 + (k : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : ν + (m : ℂ) + 1 ≠ 0 := by
      intro h
      apply hν
      have := congr_arg Complex.im h
      simp at this
      exact this
    have h1 : ν + ((m + 1 : ℕ) : ℂ) + 1 = (ν + (m : ℂ) + 1) + 1 := by
      push_cast
      ring
    rw [h1, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

lemma norm_besselJ_div_lead_sub_one_le {z : ℝ} (hz : 0 < z) {ν : ℂ} (hν : ν.im ≠ 0) :
    ‖besselJ ν z / ((z / 2 : ℂ) ^ ν / Complex.Gamma (ν + 1)) - 1‖ ≤
      Real.exp ((z / 2) ^ 2 / |ν.im|) - 1 := by
  set w : ℂ := (z : ℂ) / 2
  have hw : w ≠ 0 := by
    simp [w, hz.ne']
  have hG : Complex.Gamma (ν + 1) ≠ 0 :=
    Gamma_ne_zero_of_im_ne_zero (by simpa using hν)
  set c : ℂ := w ^ ν / Complex.Gamma (ν + 1)
  have hc : c ≠ 0 := by
    refine div_ne_zero ?_ hG
    exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hw))
  set a : ℕ → ℂ := fun m =>
    (-1 : ℂ) ^ m * w ^ (2 * m) /
      ((m.factorial : ℂ) * ∏ k ∈ Finset.range m, (ν + 1 + (k : ℂ)))
  have hterm : ∀ m : ℕ,
      ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * Complex.Gamma (ν + m + 1))) *
        ((z : ℂ) / 2) ^ (ν + 2 * (m : ℂ)) = c * a m := by
    intro m
    have hpow : w ^ (ν + 2 * (m : ℂ)) = w ^ ν * w ^ (2 * m) := by
      rw [Complex.cpow_add _ _ hw]
      have h2m : (2 : ℂ) * (m : ℂ) = ((2 * m : ℕ) : ℂ) := by push_cast; ring
      rw [h2m, Complex.cpow_natCast]
    have hgam := Gamma_add_nat_add_one hν m
    change ((-1 : ℂ) ^ m / ((m.factorial : ℂ) * Complex.Gamma (ν + m + 1))) *
      w ^ (ν + 2 * (m : ℂ)) = c * a m
    rw [hpow, hgam]
    simp only [c, a]
    ring
  set A : ℝ := (z / 2) ^ 2 / |ν.im|
  have hy_pos : 0 < |ν.im| := abs_pos.mpr hν
  have ha_norm : ∀ m : ℕ, ‖a m‖ ≤ A ^ m / (m.factorial : ℝ) := by
    intro m
    simp only [a, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hw_norm : ‖w‖ = z / 2 := by
      simp [w, Real.norm_of_nonneg hz.le]
    rw [hw_norm]
    have hprod_ge : |ν.im| ^ m ≤ ‖∏ k ∈ Finset.range m, (ν + 1 + (k : ℂ))‖ := by
      rw [norm_prod]
      have hle : ∀ k ∈ Finset.range m, |ν.im| ≤ ‖ν + 1 + (k : ℂ)‖ := by
        intro k _
        have him : (ν + 1 + (k : ℂ)).im = ν.im := by simp
        rw [← him]
        exact Complex.abs_im_le_norm _
      calc |ν.im| ^ m
          = ∏ _k ∈ Finset.range m, |ν.im| := by simp
        _ ≤ ∏ k ∈ Finset.range m, ‖ν + 1 + (k : ℂ)‖ :=
            Finset.prod_le_prod (fun _ _ => hy_pos.le) hle
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hprod_pos : 0 < ‖∏ k ∈ Finset.range m, (ν + 1 + (k : ℂ))‖ :=
      lt_of_lt_of_le (pow_pos hy_pos m) hprod_ge
    calc (z / 2) ^ (2 * m) / ((m.factorial : ℝ) * ‖∏ k ∈ Finset.range m, (ν + 1 + (k : ℂ))‖)
        ≤ (z / 2) ^ (2 * m) / ((m.factorial : ℝ) * |ν.im| ^ m) := by
          gcongr
      _ = A ^ m / (m.factorial : ℝ) := by
          simp only [A, div_pow, pow_mul]
          field_simp
  have hsum_exp : Summable (fun m : ℕ => A ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial A
  have hsum_a : Summable a := Summable.of_norm_bounded hsum_exp ha_norm
  have hbessel : besselJ ν z = c * ∑' m : ℕ, a m := by
    unfold besselJ
    simp_rw [hterm]
    exact tsum_mul_left
  have ha0 : a 0 = 1 := by simp [a]
  have hdiv : besselJ ν z / c - 1 = ∑' m : ℕ, a (m + 1) := by
    rw [hbessel, mul_div_cancel_left₀ _ hc, hsum_a.tsum_eq_zero_add, ha0, add_sub_cancel_left]
  change ‖besselJ ν z / c - 1‖ ≤ Real.exp A - 1
  rw [hdiv]
  have hsum_a_shift : Summable (fun m : ℕ => a (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_a
  have hsum_exp_shift : Summable (fun m : ℕ => A ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum_exp
  have hexp_eq : Real.exp A = ∑' m : ℕ, A ^ m / (m.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp_shift : ∑' m : ℕ, A ^ (m + 1) / ((m + 1).factorial : ℝ) = Real.exp A - 1 := by
    have h0 := hsum_exp.tsum_eq_zero_add
    rw [← hexp_eq] at h0
    simp at h0
    linarith
  calc ‖∑' m : ℕ, a (m + 1)‖
      ≤ ∑' m : ℕ, ‖a (m + 1)‖ := norm_tsum_le_tsum_norm hsum_a_shift.norm
    _ ≤ ∑' m : ℕ, A ^ (m + 1) / ((m + 1).factorial : ℝ) :=
        hsum_a_shift.norm.tsum_le_tsum (fun m => ha_norm (m + 1)) hsum_exp_shift
    _ = Real.exp A - 1 := hexp_shift

lemma tendsto_besselJ_div_lead_of_im_atTop {z : ℝ} (hz : 0 < z) {ν : ℝ → ℂ}
    (hν : Tendsto (fun r => |(ν r).im|) atTop atTop) :
    Tendsto (fun r => besselJ (ν r) z / ((z / 2 : ℂ) ^ (ν r) / Complex.Gamma (ν r + 1)))
      atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ r in atTop,
      ‖besselJ (ν r) z / ((z / 2 : ℂ) ^ (ν r) / Complex.Gamma (ν r + 1)) - 1‖ ≤
        Real.exp ((z / 2) ^ 2 / |(ν r).im|) - 1 := by
    filter_upwards [hν.eventually_gt_atTop 0] with r hr
    exact norm_besselJ_div_lead_sub_one_le hz (abs_pos.mp hr)
  have hzero : Tendsto (fun r => Real.exp ((z / 2) ^ 2 / |(ν r).im|) - 1) atTop (nhds 0) := by
    have h1 : Tendsto (fun r => (z / 2) ^ 2 / |(ν r).im|) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hν
    simpa using (Real.continuous_exp.tendsto 0 |>.comp h1).sub_const 1
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hzero

lemma tendsto_abs_im_rayOrder {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto (fun r : ℝ => |(rayOrder r θ).im|) atTop atTop := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h1 : Tendsto (fun r : ℝ => r * Real.sin θ) atTop atTop :=
    tendsto_id.atTop_mul_const hsin
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [rayOrder_im, abs_of_nonneg (mul_nonneg hr hsin.le)]

lemma tendsto_besselJ_div_lead {z : ℝ} (hz : 0 < z) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto
      (fun r : ℝ =>
        besselJ (rayOrder r θ) z /
          ((z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1)))
      atTop (nhds 1) :=
  tendsto_besselJ_div_lead_of_im_atTop hz (tendsto_abs_im_rayOrder hθ0 hθπ)

lemma tendsto_besselJ_neg_div_lead {z : ℝ} (hz : 0 < z) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto
      (fun r : ℝ =>
        besselJ (-rayOrder r θ) z /
          ((z / 2 : ℂ) ^ (-rayOrder r θ) / Complex.Gamma (-rayOrder r θ + 1)))
      atTop (nhds 1) := by
  apply tendsto_besselJ_div_lead_of_im_atTop hz
  simpa only [Complex.neg_im, abs_neg] using tendsto_abs_im_rayOrder hθ0 hθπ

-- Lower bound on Gamma in the right half-plane

lemma sum_inv_sq_add_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / (x + (k : ℝ)) ^ 2 ≤ 2 / x - 1 / (x + (n : ℝ)) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h1 : 1 / x ^ 2 ≤ 1 / x := by
      rw [div_le_div_iff₀ (pow_pos hxpos 2) hxpos]
      nlinarith
    have h2 : 2 / x - 1 / x = 1 / x := by ring
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : 0 < x + (n : ℝ) := by positivity
    have hpos2 : 0 < x + ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / (x + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
        1 / (x + (n : ℝ)) - 1 / (x + ((n + 1 : ℕ) : ℝ)) := by
      have hdiff : 1 / (x + (n : ℝ)) - 1 / (x + ((n + 1 : ℕ) : ℝ)) =
          1 / ((x + (n : ℝ)) * (x + ((n + 1 : ℕ) : ℝ))) := by
        push_cast
        field_simp
        ring
      rw [hdiff, div_le_div_iff₀ (pow_pos hpos2 2) (mul_pos hpos1 hpos2)]
      push_cast
      nlinarith
    linarith

lemma norm_Gamma_ge_real_mul_exp {s : ℂ} (hs : 1 ≤ s.re) :
    Real.Gamma s.re * Real.exp (-s.im ^ 2 / s.re) ≤ ‖Complex.Gamma s‖ := by
  set x : ℝ := s.re
  set y : ℝ := s.im
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hs
  have ht1 : Tendsto (fun n : ℕ => ‖Complex.GammaSeq s n‖) atTop (nhds ‖Complex.Gamma s‖) :=
    (Complex.GammaSeq_tendsto_Gamma s).norm
  have ht2 : Tendsto (fun n : ℕ => ‖Complex.GammaSeq (x : ℂ) n‖ * Real.exp (-y ^ 2 / x))
      atTop (nhds (Real.Gamma x * Real.exp (-y ^ 2 / x))) := by
    have hG : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
      rw [Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hxpos).le]
    rw [← hG]
    exact (Complex.GammaSeq_tendsto_Gamma (x : ℂ)).norm.mul_const _
  apply le_of_tendsto_of_tendsto ht2 ht1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  unfold Complex.GammaSeq
  rw [norm_div, norm_div, norm_mul, norm_mul]
  have hpow : ‖((n : ℂ) ^ s)‖ = ‖((n : ℂ) ^ (x : ℂ))‖ := by
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos s,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos (x : ℂ)]
    simp [x]
  rw [hpow]
  set N : ℝ := ‖(n : ℂ) ^ (x : ℂ)‖ * ‖(n.factorial : ℂ)‖
  have hN_nonneg : 0 ≤ N := by positivity
  set P1 : ℝ := ‖∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))‖
  set P2 : ℝ := ‖∏ j ∈ Finset.range (n + 1), ((x : ℂ) + (j : ℂ))‖
  have hP2_eq : P2 = ∏ j ∈ Finset.range (n + 1), (x + (j : ℝ)) := by
    simp only [P2, norm_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hP2_pos : 0 < P2 := by
    rw [hP2_eq]
    exact Finset.prod_pos fun j _ => by positivity
  have hP1_pos : 0 < P1 := by
    simp only [P1, norm_prod]
    apply Finset.prod_pos
    intro j _
    have hre : 0 < (s + (j : ℂ)).re := by simp [x]; positivity
    exact norm_pos_iff.mpr fun h => by rw [h] at hre; simp at hre
  have hP1_sq : P1 ^ 2 ≤ P2 ^ 2 * Real.exp (2 * y ^ 2 / x) := by
    have h1 : P1 ^ 2 = ∏ j ∈ Finset.range (n + 1), ((x + (j : ℝ)) ^ 2 + y ^ 2) := by
      simp only [P1, norm_prod, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro j _
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [x, y]
      ring
    have h2 : P2 ^ 2 = ∏ j ∈ Finset.range (n + 1), (x + (j : ℝ)) ^ 2 := by
      rw [hP2_eq, ← Finset.prod_pow]
    rw [h1, h2]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (x + (j : ℝ)) ^ 2 + y ^ 2 ≤
          (x + (j : ℝ)) ^ 2 * Real.exp (y ^ 2 / (x + (j : ℝ)) ^ 2) := by
      intro j _
      have hjpos : 0 < (x + (j : ℝ)) ^ 2 := by positivity
      have hadd := Real.add_one_le_exp (y ^ 2 / (x + (j : ℝ)) ^ 2)
      have hmul := mul_le_mul_of_nonneg_left hadd hjpos.le
      have hlhs : (x + (j : ℝ)) ^ 2 * (y ^ 2 / (x + (j : ℝ)) ^ 2 + 1) =
          (x + (j : ℝ)) ^ 2 + y ^ 2 := by
        field_simp
        ring
      linarith
    have hprod_le :
        ∏ j ∈ Finset.range (n + 1), ((x + (j : ℝ)) ^ 2 + y ^ 2) ≤
          ∏ j ∈ Finset.range (n + 1),
            ((x + (j : ℝ)) ^ 2 * Real.exp (y ^ 2 / (x + (j : ℝ)) ^ 2)) :=
      Finset.prod_le_prod (fun j _ => by positivity) hterm
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod_le
    have hsum_le : ∑ j ∈ Finset.range (n + 1), y ^ 2 / (x + (j : ℝ)) ^ 2 ≤ 2 * y ^ 2 / x := by
      have h0 := sum_inv_sq_add_le hs n
      have h1' : ∑ j ∈ Finset.range (n + 1), 1 / (x + (j : ℝ)) ^ 2 ≤ 2 / x := by
        have : 0 ≤ 1 / (x + (n : ℝ)) := by positivity
        linarith
      calc ∑ j ∈ Finset.range (n + 1), y ^ 2 / (x + (j : ℝ)) ^ 2
          = y ^ 2 * ∑ j ∈ Finset.range (n + 1), 1 / (x + (j : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ ≤ y ^ 2 * (2 / x) := mul_le_mul_of_nonneg_left h1' (sq_nonneg y)
        _ = 2 * y ^ 2 / x := by ring
    exact hprod_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (by positivity))
  have hP1_le : P1 ≤ P2 * Real.exp (y ^ 2 / x) := by
    have hsq : (P2 * Real.exp (y ^ 2 / x)) ^ 2 = P2 ^ 2 * Real.exp (2 * y ^ 2 / x) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    have hpos : 0 ≤ P2 * Real.exp (y ^ 2 / x) := mul_nonneg hP2_pos.le (Real.exp_pos _).le
    nlinarith [hP1_pos, hpos, hP1_sq, hsq]
  have hdiv_le : Real.exp (-y ^ 2 / x) / P2 ≤ 1 / P1 := by
    rw [div_le_div_iff₀ hP2_pos hP1_pos, one_mul]
    calc Real.exp (-y ^ 2 / x) * P1
        ≤ Real.exp (-y ^ 2 / x) * (P2 * Real.exp (y ^ 2 / x)) :=
          mul_le_mul_of_nonneg_left hP1_le (Real.exp_pos _).le
      _ = P2 * (Real.exp (-y ^ 2 / x) * Real.exp (y ^ 2 / x)) := by ring
      _ = P2 := by
          rw [← Real.exp_add]
          have : -y ^ 2 / x + y ^ 2 / x = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  calc N / P2 * Real.exp (-y ^ 2 / x)
      = N * (Real.exp (-y ^ 2 / x) / P2) := by ring
    _ ≤ N * (1 / P1) := mul_le_mul_of_nonneg_left hdiv_le hN_nonneg
    _ = N / P1 := by ring

lemma real_Gamma_eventually_ge_exp (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (K * x) ≤ Real.Gamma x := by
  set M : ℝ := max K 0
  have hM : 0 ≤ M := le_max_right K 0
  set C : ℝ := Real.exp M
  have hC_pos : 0 < C := Real.exp_pos M
  have hC_ge1 : 1 ≤ C := Real.one_le_exp hM
  have ht : Tendsto (fun k : ℕ => C ^ k / (k.factorial : ℝ)) atTop (nhds 0) :=
    (Real.summable_pow_div_factorial C).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, C ^ k / (k.factorial : ℝ) < (C ^ 2)⁻¹ :=
    ht.eventually (gt_mem_nhds (inv_pos.mpr (pow_pos hC_pos 2)))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [eventually_atTop]
  refine ⟨max 2 ((N + 1 : ℕ) : ℝ), fun x hx => ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxN : ((N + 1 : ℕ) : ℝ) ≤ x := (le_max_right _ _).trans hx
  set n : ℕ := ⌊x⌋₊
  have hn2 : 2 ≤ n := Nat.le_floor hx2
  have hnN : N + 1 ≤ n := Nat.le_floor hxN
  have hnm1 : N ≤ n - 1 := by omega
  have hkn : C ^ (n - 1) / ((n - 1).factorial : ℝ) < (C ^ 2)⁻¹ := hN (n - 1) hnm1
  have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
  have hpow_le_fac : C ^ (n + 1) ≤ ((n - 1).factorial : ℝ) := by
    have h1 : C ^ (n - 1) * C ^ 2 ≤ ((n - 1).factorial : ℝ) := by
      have hlt := (div_lt_iff₀ hfac_pos).mp hkn
      have hmul := mul_lt_mul_of_pos_right hlt (pow_pos hC_pos 2)
      have hrhs : (C ^ 2)⁻¹ * ((n - 1).factorial : ℝ) * C ^ 2 = ((n - 1).factorial : ℝ) := by
        field_simp [hC_pos.ne']
      linarith
    have h2 : n - 1 + 2 = n + 1 := by omega
    rw [← pow_add, h2] at h1
    exact h1
  have hGamma_ge : ((n - 1).factorial : ℝ) ≤ Real.Gamma x := by
    have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn h2n hx2 hnx
    have hnat : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
      have hne : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have : n - 1 + 1 = n := by omega
        exact_mod_cast this.symm
      rw [hne, Real.Gamma_nat_eq_factorial]
    rwa [hnat] at hmono
  have hexp_le : Real.exp (K * x) ≤ C ^ (n + 1) := by
    have hxn : x ≤ (n + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_floor_add_one x).le
    calc Real.exp (K * x)
        ≤ Real.exp (M * x) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (le_max_left K 0) (by linarith)
      _ ≤ Real.exp (M * ((n + 1 : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left hxn hM
      _ = C ^ (n + 1) := by
          simp only [C, ← Real.exp_nat_mul]
          congr 1
          ring
  exact hexp_le.trans (hpow_le_fac.trans hGamma_ge)

lemma norm_Gamma_ray_eventually_ge_exp {a : ℝ} (ha : 0 < a) (b L : ℝ) :
    ∀ᶠ r : ℝ in atTop, Real.exp (L * r) ≤ ‖Complex.Gamma (⟨a * r, b * r⟩ : ℂ)‖ := by
  set K : ℝ := (L + b ^ 2 / a) / a
  have hGamma := (tendsto_id.const_mul_atTop ha).eventually (real_Gamma_eventually_ge_exp K)
  filter_upwards [hGamma, eventually_ge_atTop (1 / a)] with r hGr hr
  have har : 1 ≤ a * r := by
    have := mul_le_mul_of_nonneg_left hr ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have hlow := norm_Gamma_ge_real_mul_exp (s := (⟨a * r, b * r⟩ : ℂ)) (by simpa using har)
  simp only at hlow
  have hrpos : 0 < r := by
    have : 0 < 1 / a := by positivity
    linarith
  have hexp_eq : Real.exp (K * (a * r)) * Real.exp (-(b * r) ^ 2 / (a * r)) = Real.exp (L * r) := by
    rw [← Real.exp_add]
    congr 1
    simp only [K]
    field_simp
    ring
  calc Real.exp (L * r)
      = Real.exp (K * (a * r)) * Real.exp (-(b * r) ^ 2 / (a * r)) := hexp_eq.symm
    _ ≤ Real.Gamma (a * r) * Real.exp (-(b * r) ^ 2 / (a * r)) :=
        mul_le_mul_of_nonneg_right hGr (Real.exp_pos _).le
    _ ≤ ‖Complex.Gamma (⟨a * r, b * r⟩ : ℂ)‖ := hlow

-- Algebraic identities for hankelH1

noncomputable def expIPi (ν : ℂ) : ℂ := Complex.exp (Complex.I * Real.pi * ν)

lemma I_mul_sin_pi (ν : ℂ) :
    Complex.I * Complex.sin (Real.pi * ν) = (expIPi ν - (expIPi ν)⁻¹) / 2 := by
  rw [Complex.sin]
  simp only [expIPi, ← Complex.exp_neg]
  have h1 : (Real.pi : ℂ) * ν * Complex.I = Complex.I * Real.pi * ν := by ring
  have h2 : -((Real.pi : ℂ) * ν) * Complex.I = -(Complex.I * Real.pi * ν) := by ring
  rw [h1, h2]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc Complex.I * ((Complex.exp (-(Complex.I * Real.pi * ν)) -
          Complex.exp (Complex.I * Real.pi * ν)) * Complex.I / 2)
      = (Complex.I * Complex.I) * (Complex.exp (-(Complex.I * Real.pi * ν)) -
          Complex.exp (Complex.I * Real.pi * ν)) / 2 := by ring
    _ = (Complex.exp (Complex.I * Real.pi * ν) -
          Complex.exp (-(Complex.I * Real.pi * ν))) / 2 := by rw [hI]; ring

lemma norm_expIPi_rayOrder (r θ : ℝ) :
    ‖expIPi (rayOrder r θ)‖ = Real.exp (-Real.pi * r * Real.sin θ) := by
  simp only [expIPi, Complex.norm_exp]
  congr 1
  have hre : (Complex.I * (Real.pi : ℂ) * rayOrder r θ).re = -Real.pi * (rayOrder r θ).im := by
    rw [mul_assoc, Complex.mul_re]
    simp [Complex.mul_im]
  rw [hre, rayOrder_im]
  ring

lemma tendsto_expIPi_rayOrder {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Tendsto (fun r : ℝ => expIPi (rayOrder r θ)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_expIPi_rayOrder]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h1 : Tendsto (fun r : ℝ => -Real.pi * r * Real.sin θ) atTop atBot := by
    have : (fun r : ℝ => -Real.pi * r * Real.sin θ) = fun r => r * (-Real.pi * Real.sin θ) := by
      ext r; ring
    rw [this]
    exact tendsto_id.atTop_mul_const_of_neg (by nlinarith [Real.pi_pos])
  exact Real.tendsto_exp_atBot.comp h1

lemma one_sub_expIPi_sq_ne_zero {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    1 - expIPi (rayOrder r θ) ^ 2 ≠ 0 := by
  intro h
  have h1 : expIPi (rayOrder r θ) ^ 2 = 1 := by
    have := sub_eq_zero.mp h
    exact this.symm
  have hnorm : ‖expIPi (rayOrder r θ) ^ 2‖ = 1 := by rw [h1, norm_one]
  rw [norm_pow, norm_expIPi_rayOrder] at hnorm
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hlt : Real.exp (-Real.pi * r * Real.sin θ) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < Real.pi * r * Real.sin θ := mul_pos (mul_pos Real.pi_pos hr) hsin
    linarith
  have hsq : Real.exp (-Real.pi * r * Real.sin θ) ^ 2 < 1 := by nlinarith [Real.exp_pos (-Real.pi * r * Real.sin θ)]
  linarith

lemma hankelH1_eq {ν z : ℂ} (hE : 1 - expIPi ν ^ 2 ≠ 0) :
    hankelH1 ν z = (2 / (1 - expIPi ν ^ 2)) * (besselJ ν z - expIPi ν * besselJ (-ν) z) := by
  unfold hankelH1
  rw [I_mul_sin_pi]
  have hEnz : expIPi ν ≠ 0 := Complex.exp_ne_zero _
  have hneg : Complex.exp (-Complex.I * Real.pi * ν) = (expIPi ν)⁻¹ := by
    simp only [expIPi, ← Complex.exp_neg]
    congr 1
    ring
  rw [hneg]
  have hden : (expIPi ν - (expIPi ν)⁻¹) / 2 ≠ 0 := by
    intro h
    apply hE
    have h1 : expIPi ν - (expIPi ν)⁻¹ = 0 := by
      have := div_eq_zero_iff.mp h
      exact this.resolve_right (by norm_num)
    have h2 : expIPi ν ^ 2 - 1 = 0 := by
      have := congr_arg (fun u => expIPi ν * u) h1
      simp only [mul_sub, mul_zero, mul_inv_cancel₀ hEnz, ← sq] at this
      exact this
    linear_combination -h2
  rw [div_eq_iff hden]
  field_simp [hEnz, hE]
  ring

lemma hankelH1_sub_two_besselJ {ν z : ℂ} (hE : 1 - expIPi ν ^ 2 ≠ 0) :
    hankelH1 ν z - 2 * besselJ ν z =
      (2 / (1 - expIPi ν ^ 2)) * (expIPi ν ^ 2 * besselJ ν z - expIPi ν * besselJ (-ν) z) := by
  rw [hankelH1_eq hE]
  field_simp [hE]
  ring

lemma hankelH1_div_two_besselJ {ν z : ℂ} (hE : 1 - expIPi ν ^ 2 ≠ 0) (hJ : besselJ ν z ≠ 0) :
    hankelH1 ν z / (2 * besselJ ν z) =
      (1 / (1 - expIPi ν ^ 2)) * (1 - expIPi ν * besselJ (-ν) z / besselJ ν z) := by
  rw [hankelH1_eq hE]
  field_simp [hE, hJ]

-- Part 2: 0 < theta < pi / 2

lemma norm_cpow_half_eq_exp {z : ℝ} (hz : 0 < z) (ν : ℂ) :
    ‖((z : ℂ) / 2) ^ ν‖ = Real.exp (ν.re * Real.log (z / 2)) := by
  have hz2 : 0 < z / 2 := by linarith
  have hcast : ((z : ℂ) / 2) = ((z / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hz2, Real.rpow_def_of_pos hz2]
  ring_nf

lemma tendsto_besselJ_zero_of_lt_pi_div_two {z : ℝ} (hz : 0 < z) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2) :
    Tendsto (fun r : ℝ => ‖besselJ (rayOrder r θ) z‖) atTop (nhds 0) := by
  have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hlead := tendsto_besselJ_div_lead hz hθ0 hθπ
  have hG := norm_Gamma_ray_eventually_ge_exp hcos (Real.sin θ)
    (Real.cos θ * Real.log (z / 2) + 1)
  have hq : ∀ᶠ r : ℝ in atTop,
      ‖besselJ (rayOrder r θ) z /
        ((z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1))‖ ≤ 2 := by
    have hnorm := hlead.norm
    rw [norm_one] at hnorm
    exact hnorm.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hbound : ∀ᶠ r : ℝ in atTop, ‖besselJ (rayOrder r θ) z‖ ≤ 2 * Real.exp (-r) := by
    filter_upwards [hG, hq, eventually_ge_atTop (1 : ℝ)] with r hGr hqr hr1
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hνne : rayOrder r θ ≠ 0 := rayOrder_ne_zero hr0
    have hGne : Complex.Gamma (rayOrder r θ + 1) ≠ 0 := by
      apply Gamma_ne_zero_of_im_ne_zero
      rw [Complex.add_im, Complex.one_im, add_zero, rayOrder_im]
      exact (mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)).ne'
    have hcpne : ((z : ℂ) / 2) ^ (rayOrder r θ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp [hz.ne']))
    have hdivne : ((z : ℂ) / 2) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1) ≠ 0 :=
      div_ne_zero hcpne hGne
    have hJeq : ‖besselJ (rayOrder r θ) z‖ =
        ‖besselJ (rayOrder r θ) z /
          (((z : ℂ) / 2) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1))‖ *
          (‖((z : ℂ) / 2) ^ (rayOrder r θ)‖ / ‖Complex.Gamma (rayOrder r θ + 1)‖) := by
      rw [norm_div, norm_div]
      field_simp [norm_ne_zero_iff.mpr hGne, norm_ne_zero_iff.mpr hcpne]
    rw [hJeq]
    have hG1 : ‖Complex.Gamma (rayOrder r θ + 1)‖ = r * ‖Complex.Gamma (rayOrder r θ)‖ := by
      rw [Complex.Gamma_add_one _ hνne, norm_mul, norm_rayOrder hr0.le]
    have hGge : Real.exp ((Real.cos θ * Real.log (z / 2) + 1) * r) ≤
        ‖Complex.Gamma (rayOrder r θ + 1)‖ := by
      rw [hG1]
      have hmk : (⟨Real.cos θ * r, Real.sin θ * r⟩ : ℂ) = rayOrder r θ := by
        rw [rayOrder_eq_mk]
        congr 1 <;> ring
      rw [hmk] at hGr
      calc Real.exp ((Real.cos θ * Real.log (z / 2) + 1) * r)
          = 1 * Real.exp ((Real.cos θ * Real.log (z / 2) + 1) * r) := (one_mul _).symm
        _ ≤ r * ‖Complex.Gamma (rayOrder r θ)‖ :=
            mul_le_mul hr1 hGr (Real.exp_pos _).le hr0.le
    have hcp : ‖((z : ℂ) / 2) ^ (rayOrder r θ)‖ =
        Real.exp (Real.cos θ * Real.log (z / 2) * r) := by
      rw [norm_cpow_half_eq_exp hz, rayOrder_re]
      ring_nf
    have hratio : ‖((z : ℂ) / 2) ^ (rayOrder r θ)‖ / ‖Complex.Gamma (rayOrder r θ + 1)‖ ≤
        Real.exp (-r) := by
      rw [hcp]
      calc Real.exp (Real.cos θ * Real.log (z / 2) * r) / ‖Complex.Gamma (rayOrder r θ + 1)‖
          ≤ Real.exp (Real.cos θ * Real.log (z / 2) * r) /
              Real.exp ((Real.cos θ * Real.log (z / 2) + 1) * r) := by
            gcongr
        _ = Real.exp (-r) := by
            rw [← Real.exp_sub]
            congr 1
            ring
    exact mul_le_mul hqr hratio (by positivity) (by norm_num)
  have hzero : Tendsto (fun r : ℝ => 2 * Real.exp (-r)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hzero

lemma tendsto_expIPi_mul_besselJ_neg_atTop {z : ℝ} (hz : 0 < z) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2) :
    Tendsto (fun r : ℝ => ‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖) atTop atTop := by
  have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hlead := tendsto_besselJ_neg_div_lead hz hθ0 hθπ
  have hE := tendsto_expIPi_rayOrder hθ0 hθπ
  have hG := norm_Gamma_ray_eventually_ge_exp hcos (Real.sin θ)
    (Real.cos θ * Real.log (z / 2) + 1)
  have hq : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) ≤ ‖besselJ (-rayOrder r θ) z /
        ((z / 2 : ℂ) ^ (-rayOrder r θ) / Complex.Gamma (-rayOrder r θ + 1))‖ := by
    have hnorm := hlead.norm
    rw [norm_one] at hnorm
    exact hnorm.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hE2 : ∀ᶠ r : ℝ in atTop, (1 / 2 : ℝ) ≤ ‖expIPi (rayOrder r θ) ^ 2 - 1‖ := by
    have ht : Tendsto (fun r : ℝ => ‖expIPi (rayOrder r θ) ^ 2 - 1‖) atTop (nhds 1) := by
      have h1 : Tendsto (fun r : ℝ => expIPi (rayOrder r θ) ^ 2 - 1) atTop (nhds (-1)) := by
        simpa using (hE.pow 2).sub_const 1
      simpa using h1.norm
    exact ht.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hbound : ∀ᶠ r : ℝ in atTop,
      (1 / (8 * Real.pi)) * Real.exp r ≤
        ‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ := by
    filter_upwards [hG, hq, hE2, eventually_gt_atTop (0 : ℝ)] with r hGr hqr hE2r hr0
    set ν : ℂ := rayOrder r θ
    have hG1ne : Complex.Gamma (-ν + 1) ≠ 0 := by
      apply Gamma_ne_zero_of_im_ne_zero
      simp [ν, rayOrder_im]
      exact ⟨hr0.ne', (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'⟩
    have hcpne : ((z : ℂ) / 2) ^ (-ν) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp [hz.ne']))
    have hJeq : ‖besselJ (-ν) z‖ =
        ‖besselJ (-ν) z / (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (-ν + 1))‖ *
          (‖((z : ℂ) / 2) ^ (-ν)‖ / ‖Complex.Gamma (-ν + 1)‖) := by
      rw [norm_div, norm_div]
      field_simp [norm_ne_zero_iff.mpr hG1ne, norm_ne_zero_iff.mpr hcpne]
    -- Euler reflection: Gamma ν * Gamma (1 - ν) = π / sin (π * ν)
    have hrefl : Complex.Gamma ν * Complex.Gamma (-ν + 1) =
        (Real.pi : ℂ) / Complex.sin (Real.pi * ν) := by
      have h1 : -ν + 1 = 1 - ν := by ring
      rw [h1]
      exact Complex.Gamma_mul_Gamma_one_sub ν
    have hEsin : expIPi ν * (Complex.I * Complex.sin (Real.pi * ν)) = (expIPi ν ^ 2 - 1) / 2 := by
      rw [I_mul_sin_pi]
      have hEnz : expIPi ν ≠ 0 := Complex.exp_ne_zero _
      field_simp [hEnz]
    have hnorm_Esin : ‖expIPi ν * Complex.sin (Real.pi * ν)‖ = ‖expIPi ν ^ 2 - 1‖ / 2 := by
      have h1 : ‖expIPi ν * (Complex.I * Complex.sin (Real.pi * ν))‖ =
          ‖expIPi ν * Complex.sin (Real.pi * ν)‖ := by
        rw [← mul_assoc, mul_comm (expIPi ν) Complex.I, mul_assoc, norm_mul, Complex.norm_I, one_mul]
      rw [← h1, hEsin, norm_div]
      simp
    have hE_div_G : ‖expIPi ν‖ / ‖Complex.Gamma (-ν + 1)‖ =
        ‖expIPi ν ^ 2 - 1‖ / (2 * Real.pi) * ‖Complex.Gamma ν‖ := by
      have hsin_ne : Complex.sin (Real.pi * ν) ≠ 0 := by
        intro h
        have := congr_arg (fun u => expIPi ν * (Complex.I * u)) h
        simp only [mul_zero, hEsin] at this
        have h1 : expIPi ν ^ 2 - 1 = 0 := (div_eq_zero_iff.mp this).resolve_right (by norm_num)
        have h2 : 1 - expIPi ν ^ 2 = 0 := by linear_combination -h1
        exact one_sub_expIPi_sq_ne_zero hr0 hθ0 hθπ h2
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hinv : expIPi ν / Complex.Gamma (-ν + 1) =
          (expIPi ν * Complex.sin (Real.pi * ν) / (Real.pi : ℂ)) * Complex.Gamma ν := by
        have hprod := congr_arg (fun u => u * Complex.sin (Real.pi * ν)) hrefl
        rw [div_mul_cancel₀ _ hsin_ne] at hprod
        have hG1 : Complex.Gamma (-ν + 1) ≠ 0 := hG1ne
        field_simp [hG1, hpi_ne]
        calc expIPi ν * (Real.pi : ℂ)
            = expIPi ν * (Complex.Gamma ν * Complex.Gamma (-ν + 1) *
                Complex.sin ((Real.pi : ℂ) * ν)) := by rw [hprod]
          _ = expIPi ν * Complex.Gamma (-ν + 1) * Complex.sin (ν * (Real.pi : ℂ)) *
                Complex.Gamma ν := by
                rw [mul_comm ν (Real.pi : ℂ)]
                ring
      calc ‖expIPi ν‖ / ‖Complex.Gamma (-ν + 1)‖
          = ‖expIPi ν / Complex.Gamma (-ν + 1)‖ := (norm_div _ _).symm
        _ = ‖expIPi ν * Complex.sin (Real.pi * ν)‖ / Real.pi * ‖Complex.Gamma ν‖ := by
            rw [hinv, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        _ = ‖expIPi ν ^ 2 - 1‖ / (2 * Real.pi) * ‖Complex.Gamma ν‖ := by
            rw [hnorm_Esin]; ring
    have hcp : ‖((z : ℂ) / 2) ^ (-ν)‖ = Real.exp (-Real.cos θ * Real.log (z / 2) * r) := by
      rw [norm_cpow_half_eq_exp hz, Complex.neg_re, rayOrder_re]
      ring_nf
    have hmk : (⟨Real.cos θ * r, Real.sin θ * r⟩ : ℂ) = ν := by
      change (⟨Real.cos θ * r, Real.sin θ * r⟩ : ℂ) = rayOrder r θ
      rw [rayOrder_eq_mk]
      congr 1 <;> ring
    rw [hmk] at hGr
    have hprod_ge : Real.exp r ≤ ‖((z : ℂ) / 2) ^ (-ν)‖ * ‖Complex.Gamma ν‖ := by
      rw [hcp]
      calc Real.exp r
          = Real.exp (-Real.cos θ * Real.log (z / 2) * r) *
              Real.exp ((Real.cos θ * Real.log (z / 2) + 1) * r) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-Real.cos θ * Real.log (z / 2) * r) * ‖Complex.Gamma ν‖ :=
            mul_le_mul_of_nonneg_left hGr (Real.exp_pos _).le
    rw [norm_mul, hJeq]
    have hrearr : ‖expIPi ν‖ *
        (‖besselJ (-ν) z / (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (-ν + 1))‖ *
          (‖((z : ℂ) / 2) ^ (-ν)‖ / ‖Complex.Gamma (-ν + 1)‖)) =
        ‖besselJ (-ν) z / (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (-ν + 1))‖ *
          (‖expIPi ν ^ 2 - 1‖ / (2 * Real.pi)) * (‖((z : ℂ) / 2) ^ (-ν)‖ * ‖Complex.Gamma ν‖) := by
      have := hE_div_G
      calc ‖expIPi ν‖ *
            (‖besselJ (-ν) z / (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (-ν + 1))‖ *
              (‖((z : ℂ) / 2) ^ (-ν)‖ / ‖Complex.Gamma (-ν + 1)‖))
          = ‖besselJ (-ν) z / (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (-ν + 1))‖ *
              (‖expIPi ν‖ / ‖Complex.Gamma (-ν + 1)‖) * ‖((z : ℂ) / 2) ^ (-ν)‖ := by ring
        _ = ‖besselJ (-ν) z / (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (-ν + 1))‖ *
              (‖expIPi ν ^ 2 - 1‖ / (2 * Real.pi)) * (‖((z : ℂ) / 2) ^ (-ν)‖ * ‖Complex.Gamma ν‖) := by
            rw [this]; ring
    rw [hrearr]
    have hcoeff : (1 / (8 * Real.pi)) ≤
        ‖besselJ (-ν) z / (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (-ν + 1))‖ *
          (‖expIPi ν ^ 2 - 1‖ / (2 * Real.pi)) := by
      have h1 : (1 / 2 : ℝ) / (2 * Real.pi) ≤ ‖expIPi ν ^ 2 - 1‖ / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hE2r (by positivity)
      calc (1 / (8 * Real.pi))
          = (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (2 * Real.pi)) := by ring
        _ ≤ ‖besselJ (-ν) z / (((z : ℂ) / 2) ^ (-ν) / Complex.Gamma (-ν + 1))‖ *
              (‖expIPi ν ^ 2 - 1‖ / (2 * Real.pi)) :=
            mul_le_mul hqr h1 (by positivity) (norm_nonneg _)
    exact mul_le_mul hcoeff hprod_ge (Real.exp_pos _).le (by positivity)
  have htop : Tendsto (fun r : ℝ => (1 / (8 * Real.pi)) * Real.exp r) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (by positivity)
  exact tendsto_atTop_mono' atTop hbound htop

lemma part2 {z : ℝ} (hz : 0 < z) {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2) :
    Tendsto (fun r : ℝ => ‖hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z)‖)
      atTop atTop ∧
    Tendsto (fun r : ℝ => ‖hankelH1 (rayOrder r θ) z - 2 * besselJ (rayOrder r θ) z‖)
      atTop atTop ∧
    ¬ Tendsto (fun r : ℝ => hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z))
      atTop (nhds 1) ∧
    ¬ Tendsto (fun r : ℝ => hankelH1 (rayOrder r θ) z - 2 * besselJ (rayOrder r θ) z)
      atTop (nhds 0) := by
  have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
  have hE := tendsto_expIPi_rayOrder hθ0 hθπ
  have hJ0 := tendsto_besselJ_zero_of_lt_pi_div_two hz hθ0 hθ2
  have hEJneg := tendsto_expIPi_mul_besselJ_neg_atTop hz hθ0 hθ2
  have hlead := tendsto_besselJ_div_lead hz hθ0 hθπ
  have hJne : ∀ᶠ r : ℝ in atTop, besselJ (rayOrder r θ) z ≠ 0 := by
    have hqne : ∀ᶠ r : ℝ in atTop,
        besselJ (rayOrder r θ) z /
          ((z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1)) ≠ 0 :=
      hlead.eventually_ne one_ne_zero
    filter_upwards [hqne] with r hr hJ
    rw [hJ, zero_div] at hr
    exact hr rfl
  have h1E_norm : Tendsto (fun r : ℝ => ‖1 - expIPi (rayOrder r θ) ^ 2‖) atTop (nhds 1) := by
    have h1 : Tendsto (fun r : ℝ => 1 - expIPi (rayOrder r θ) ^ 2) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hE.pow 2)
    simpa using h1.norm
  have h1E_le2 : ∀ᶠ r : ℝ in atTop, ‖1 - expIPi (rayOrder r θ) ^ 2‖ ≤ 2 :=
    h1E_norm.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  -- 1. Ratio tends to atTop
  have hratio : Tendsto
      (fun r : ℝ => ‖hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z)‖)
      atTop atTop := by
    have hEJ_div_J : Tendsto
        (fun r : ℝ => ‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ /
          ‖besselJ (rayOrder r θ) z‖) atTop atTop := by
      have hJ_le1 : ∀ᶠ r : ℝ in atTop, ‖besselJ (rayOrder r θ) z‖ ≤ 1 :=
        hJ0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
      refine tendsto_atTop_mono' atTop ?_ hEJneg
      filter_upwards [hJ_le1, hJne] with r hle hne
      exact (le_div_iff₀ (norm_pos_iff.mpr hne)).mpr
        (by nlinarith [norm_nonneg (expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z)])
    have hsub : Tendsto
        (fun r : ℝ => (‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ /
          ‖besselJ (rayOrder r θ) z‖ - 1) / 2) atTop atTop :=
      (hEJ_div_J.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const
        (by norm_num : (0 : ℝ) < 1 / 2) |> fun h => h.congr (fun r => by ring)
    refine tendsto_atTop_mono' atTop ?_ hsub
    filter_upwards [eventually_gt_atTop (0 : ℝ), hJne, h1E_le2] with r hr0 hJr h1Er
    have hEne := one_sub_expIPi_sq_ne_zero hr0 hθ0 hθπ
    rw [hankelH1_div_two_besselJ hEne hJr]
    have hrhs : ‖1 / (1 - expIPi (rayOrder r θ) ^ 2) *
        (1 - expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z / besselJ (rayOrder r θ) z)‖ =
        1 / ‖1 - expIPi (rayOrder r θ) ^ 2‖ *
          ‖1 - expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z / besselJ (rayOrder r θ) z‖ := by
      rw [norm_mul, norm_div, norm_one]
    rw [hrhs]
    have h1 : ‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ / ‖besselJ (rayOrder r θ) z‖ - 1 ≤
        ‖1 - expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z / besselJ (rayOrder r θ) z‖ := by
      rw [← norm_div, ← norm_one (α := ℂ)]
      simpa only [norm_sub_rev] using norm_sub_norm_le
        (expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z / besselJ (rayOrder r θ) z) 1
    have h1E_pos : 0 < ‖1 - expIPi (rayOrder r θ) ^ 2‖ := norm_pos_iff.mpr hEne
    calc (‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ / ‖besselJ (rayOrder r θ) z‖ - 1) / 2
        ≤ ‖1 - expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z / besselJ (rayOrder r θ) z‖ / 2 :=
          div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ 1 / ‖1 - expIPi (rayOrder r θ) ^ 2‖ *
            ‖1 - expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z / besselJ (rayOrder r θ) z‖ := by
          rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, one_div]
          exact mul_le_mul_of_nonneg_right
            ((inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) h1E_pos).mpr h1Er) (norm_nonneg _)
  -- 2. Difference tends to atTop
  have hdiff : Tendsto
      (fun r : ℝ => ‖hankelH1 (rayOrder r θ) z - 2 * besselJ (rayOrder r θ) z‖)
      atTop atTop := by
    have hE2J : Tendsto (fun r : ℝ => ‖expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z‖)
        atTop (nhds 0) := by
      simp_rw [norm_mul]
      simpa using ((hE.pow 2).norm).mul hJ0
    have hE2J_le1 : ∀ᶠ r : ℝ in atTop,
        ‖expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z‖ ≤ 1 :=
      hE2J.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hsub : Tendsto
        (fun r : ℝ => ‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ - 1) atTop atTop :=
      (hEJneg.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr (fun r => by ring)
    refine tendsto_atTop_mono' atTop ?_ hsub
    filter_upwards [eventually_gt_atTop (0 : ℝ), h1E_le2, hE2J_le1] with r hr0 h1Er hE2Jr
    have hEne := one_sub_expIPi_sq_ne_zero hr0 hθ0 hθπ
    rw [hankelH1_sub_two_besselJ hEne]
    have hrhs : ‖2 / (1 - expIPi (rayOrder r θ) ^ 2) *
        (expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z -
          expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z)‖ =
        2 / ‖1 - expIPi (rayOrder r θ) ^ 2‖ *
          ‖expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z -
            expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ := by
      rw [norm_mul, norm_div]
      norm_num
    rw [hrhs]
    have h1 : ‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ - 1 ≤
        ‖expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z -
          expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ := by
      have htri := norm_sub_norm_le
        (expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z)
        (expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z)
      rw [norm_sub_rev] at htri
      linarith
    have h1E_pos : 0 < ‖1 - expIPi (rayOrder r θ) ^ 2‖ := norm_pos_iff.mpr hEne
    have hge1 : 1 ≤ 2 / ‖1 - expIPi (rayOrder r θ) ^ 2‖ := by
      rw [le_div_iff₀ h1E_pos, one_mul]
      exact h1Er
    calc ‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ - 1
        ≤ ‖expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z -
            expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ := h1
      _ = 1 * ‖expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z -
            expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ := (one_mul _).symm
      _ ≤ 2 / ‖1 - expIPi (rayOrder r θ) ^ 2‖ *
            ‖expIPi (rayOrder r θ) ^ 2 * besselJ (rayOrder r θ) z -
              expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z‖ :=
          mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)
  -- 3 & 4: Negations
  refine ⟨hratio, hdiff, ?_, ?_⟩
  · intro h
    have h1 := h.norm
    rw [norm_one] at h1
    exact not_tendsto_nhds_of_tendsto_atTop hratio 1 h1
  · intro h
    have h1 := h.norm
    rw [norm_zero] at h1
    exact not_tendsto_nhds_of_tendsto_atTop hdiff 0 h1

-- Part 3: pi / 2 < theta < pi

lemma tendsto_expIPi_mul_besselJ_neg_div_besselJ_zero {z : ℝ} (hz : 0 < z) {θ : ℝ}
    (hθ2 : Real.pi / 2 < θ) (hθπ : θ < Real.pi) :
    Tendsto
      (fun r : ℝ =>
        expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z / besselJ (rayOrder r θ) z)
      atTop (nhds 0) := by
  have hθ0 : 0 < θ := by linarith [Real.pi_pos]
  have hnegcos : 0 < -Real.cos θ := by
    have hlt : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ2 (by linarith)
    linarith
  have hlead := tendsto_besselJ_div_lead hz hθ0 hθπ
  have hlead_neg := tendsto_besselJ_neg_div_lead hz hθ0 hθπ
  have hE := tendsto_expIPi_rayOrder hθ0 hθπ
  have hG := norm_Gamma_ray_eventually_ge_exp hnegcos (-Real.sin θ)
    ((-Real.cos θ) * Real.log (z / 2) + 1)
  have hq : ∀ᶠ r : ℝ in atTop,
      ‖besselJ (-rayOrder r θ) z /
          ((z / 2 : ℂ) ^ (-rayOrder r θ) / Complex.Gamma (-rayOrder r θ + 1)) /
        (besselJ (rayOrder r θ) z /
          ((z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1)))‖ ≤ 2 := by
    have ht : Tendsto (fun r : ℝ =>
        ‖besselJ (-rayOrder r θ) z /
            ((z / 2 : ℂ) ^ (-rayOrder r θ) / Complex.Gamma (-rayOrder r θ + 1)) /
          (besselJ (rayOrder r θ) z /
            ((z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1)))‖)
        atTop (nhds 1) := by
      simpa using (hlead_neg.div hlead one_ne_zero).norm
    exact ht.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hE2 : ∀ᶠ r : ℝ in atTop, (1 / 2 : ℝ) ≤ ‖expIPi (rayOrder r θ) ^ 2 - 1‖ := by
    have ht : Tendsto (fun r : ℝ => ‖expIPi (rayOrder r θ) ^ 2 - 1‖) atTop (nhds 1) := by
      have h1 : Tendsto (fun r : ℝ => expIPi (rayOrder r θ) ^ 2 - 1) atTop (nhds (-1)) := by
        simpa using (hE.pow 2).sub_const 1
      simpa using h1.norm
    exact ht.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hE_le1 : ∀ᶠ r : ℝ in atTop, ‖expIPi (rayOrder r θ)‖ ≤ 1 := by
    have ht := hE.norm
    rw [norm_zero] at ht
    exact ht.eventually (ge_mem_nhds zero_lt_one)
  have hJne : ∀ᶠ r : ℝ in atTop, besselJ (rayOrder r θ) z ≠ 0 := by
    have hqne := hlead.eventually_ne one_ne_zero
    filter_upwards [hqne] with r hr hJ
    rw [hJ, zero_div] at hr
    exact hr rfl
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ r : ℝ in atTop,
      ‖expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z / besselJ (rayOrder r θ) z‖ ≤
        8 * Real.pi * Real.exp (-2 * r) := by
    filter_upwards [hG, hq, hE2, hE_le1, hJne, eventually_ge_atTop (1 : ℝ)]
      with r hGr hqr hE2r hE1r hJr hr1
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    set ν : ℂ := rayOrder r θ
    set w : ℂ := -ν
    have hw_ne : w ≠ 0 := neg_ne_zero.mpr (rayOrder_ne_zero hr0)
    have hnorm_w : ‖w‖ = r := by rw [norm_neg]; exact norm_rayOrder hr0.le
    have him_ne : ν.im ≠ 0 := by
      rw [rayOrder_im]
      exact (mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)).ne'
    have hGν : Complex.Gamma (ν + 1) ≠ 0 := Gamma_ne_zero_of_im_ne_zero (by simpa using him_ne)
    have hGw1 : Complex.Gamma (w + 1) ≠ 0 := Gamma_ne_zero_of_im_ne_zero (by simp [w, him_ne])
    have hGw : Complex.Gamma w ≠ 0 := Gamma_ne_zero_of_im_ne_zero (by simp [w, him_ne])
    have hcp1 : ((z : ℂ) / 2) ^ ν ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp [hz.ne']))
    have hcp2 : ((z : ℂ) / 2) ^ w ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp [hz.ne']))
    have hsin_ne : Complex.sin (Real.pi * ν) ≠ 0 := by
      intro h
      have h1 := I_mul_sin_pi ν
      rw [h, mul_zero] at h1
      have h2 : expIPi ν - (expIPi ν)⁻¹ = 0 :=
        (div_eq_zero_iff.mp h1.symm).resolve_right (by norm_num)
      have hEnz : expIPi ν ≠ 0 := Complex.exp_ne_zero _
      have h3 : expIPi ν ^ 2 - 1 = 0 := by
        have := congr_arg (fun u => expIPi ν * u) h2
        simp only [mul_sub, mul_zero, mul_inv_cancel₀ hEnz, ← sq] at this
        exact this
      exact one_sub_expIPi_sq_ne_zero hr0 hθ0 hθπ (by linear_combination -h3)
    -- Express Gamma (ν + 1) / Gamma (w + 1) via reflection for w
    have hrefl : Complex.Gamma w * Complex.Gamma (ν + 1) =
        -(Real.pi : ℂ) / Complex.sin (Real.pi * ν) := by
      have h1 : 1 - w = ν + 1 := by simp [w]; ring
      rw [← h1, Complex.Gamma_mul_Gamma_one_sub w]
      have hsinw : Complex.sin ((Real.pi : ℂ) * w) = -Complex.sin ((Real.pi : ℂ) * ν) := by
        simp only [w, mul_neg, Complex.sin_neg]
      rw [hsinw, div_neg, neg_div]
    have hGw_rec : Complex.Gamma (w + 1) = w * Complex.Gamma w :=
      Complex.Gamma_add_one w hw_ne
    have hGratio : Complex.Gamma (ν + 1) / Complex.Gamma (w + 1) =
        -(Real.pi : ℂ) / (Complex.sin (Real.pi * ν) * w * Complex.Gamma w ^ 2) := by
      rw [hGw_rec]
      have h1 : Complex.Gamma (ν + 1) =
          -(Real.pi : ℂ) / (Complex.sin (Real.pi * ν) * Complex.Gamma w) := by
        have := congr_arg (fun u => u / Complex.Gamma w) hrefl
        rw [mul_div_cancel_left₀ _ hGw, div_div] at this
        exact this
      rw [h1]
      field_simp [hsin_ne, hGw, hw_ne]
    -- Factor E * J(-ν) / J(ν)
    have hfac : expIPi ν * besselJ w z / besselJ ν z =
        (besselJ w z / (((z : ℂ) / 2) ^ w / Complex.Gamma (w + 1)) /
          (besselJ ν z / (((z : ℂ) / 2) ^ ν / Complex.Gamma (ν + 1)))) *
        (expIPi ν / Complex.sin (Real.pi * ν)) *
        (((z : ℂ) / 2) ^ w / ((z : ℂ) / 2) ^ ν) *
        (-(Real.pi : ℂ) / (w * Complex.Gamma w ^ 2)) := by
      have hGr := hGratio
      have hmain : expIPi ν * besselJ w z / besselJ ν z =
          (besselJ w z / (((z : ℂ) / 2) ^ w / Complex.Gamma (w + 1)) /
            (besselJ ν z / (((z : ℂ) / 2) ^ ν / Complex.Gamma (ν + 1)))) *
          expIPi ν *
          (((z : ℂ) / 2) ^ w / ((z : ℂ) / 2) ^ ν) *
          (Complex.Gamma (ν + 1) / Complex.Gamma (w + 1)) := by
        field_simp [hJr, hGν, hGw1, hcp1, hcp2]
      rw [hmain, hGr]
      field_simp [hsin_ne, hw_ne, hGw]
    -- Bound ‖expIPi ν / sin (π * ν)‖ ≤ 4
    have hE_div_sin : ‖expIPi ν / Complex.sin (Real.pi * ν)‖ ≤ 4 := by
      have hEnz : expIPi ν ≠ 0 := Complex.exp_ne_zero _
      have h1 : expIPi ν / (Complex.I * Complex.sin (Real.pi * ν)) =
          2 * expIPi ν ^ 2 / (expIPi ν ^ 2 - 1) := by
        rw [I_mul_sin_pi]
        have hden : expIPi ν ^ 2 - 1 ≠ 0 := by
          intro h
          exact one_sub_expIPi_sq_ne_zero hr0 hθ0 hθπ (by linear_combination -h)
        field_simp [hEnz, hden]
      have h2 : ‖expIPi ν / Complex.sin (Real.pi * ν)‖ =
          2 * ‖expIPi ν‖ ^ 2 / ‖expIPi ν ^ 2 - 1‖ := by
        have : ‖expIPi ν / Complex.sin (Real.pi * ν)‖ =
            ‖expIPi ν / (Complex.I * Complex.sin (Real.pi * ν))‖ := by
          rw [norm_div, norm_div, norm_mul, Complex.norm_I, one_mul]
        rw [this, h1, norm_div, norm_mul, norm_pow]
        norm_num
      rw [h2]
      have hsq : ‖expIPi ν‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (expIPi ν)]
      calc 2 * ‖expIPi ν‖ ^ 2 / ‖expIPi ν ^ 2 - 1‖
          ≤ 2 * 1 / (1 / 2) := by
            gcongr
        _ = 4 := by norm_num
    -- Bound ‖(z/2)^w / (z/2)^ν‖ / ‖Γ(w)‖^2 ≤ exp(-2*r)
    have hcp_ratio : ‖((z : ℂ) / 2) ^ w / ((z : ℂ) / 2) ^ ν‖ =
        Real.exp (2 * (-Real.cos θ) * Real.log (z / 2) * r) := by
      rw [norm_div, norm_cpow_half_eq_exp hz, norm_cpow_half_eq_exp hz, ← Real.exp_sub]
      congr 1
      simp only [w, ν, Complex.neg_re, rayOrder_re]
      ring
    have hmk : (⟨(-Real.cos θ) * r, (-Real.sin θ) * r⟩ : ℂ) = w :=
      (neg_rayOrder_eq_mk r θ).symm
    rw [hmk] at hGr
    have hGw_sq : Real.exp (2 * ((-Real.cos θ) * Real.log (z / 2) + 1) * r) ≤
        ‖Complex.Gamma w‖ ^ 2 := by
      calc Real.exp (2 * ((-Real.cos θ) * Real.log (z / 2) + 1) * r)
          = Real.exp (((-Real.cos θ) * Real.log (z / 2) + 1) * r) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ‖Complex.Gamma w‖ ^ 2 := by
            gcongr
    have htail : ‖((z : ℂ) / 2) ^ w / ((z : ℂ) / 2) ^ ν‖ *
        ‖-(Real.pi : ℂ) / (w * Complex.Gamma w ^ 2)‖ ≤ Real.pi * Real.exp (-2 * r) := by
      rw [hcp_ratio, norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_mul, hnorm_w, norm_pow]
      have h1 : Real.exp (2 * (-Real.cos θ) * Real.log (z / 2) * r) *
          (Real.pi / (r * ‖Complex.Gamma w‖ ^ 2)) =
          Real.pi * (Real.exp (2 * (-Real.cos θ) * Real.log (z / 2) * r) /
            (r * ‖Complex.Gamma w‖ ^ 2)) := by ring
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      calc Real.exp (2 * (-Real.cos θ) * Real.log (z / 2) * r) / (r * ‖Complex.Gamma w‖ ^ 2)
          ≤ Real.exp (2 * (-Real.cos θ) * Real.log (z / 2) * r) /
              (1 * Real.exp (2 * ((-Real.cos θ) * Real.log (z / 2) + 1) * r)) := by
            gcongr
        _ = Real.exp (-2 * r) := by
            rw [one_mul, ← Real.exp_sub]
            congr 1
            ring
    change ‖expIPi ν * besselJ w z / besselJ ν z‖ ≤ 8 * Real.pi * Real.exp (-2 * r)
    rw [hfac, norm_mul, norm_mul, norm_mul]
    calc ‖besselJ w z / (((z : ℂ) / 2) ^ w / Complex.Gamma (w + 1)) /
            (besselJ ν z / (((z : ℂ) / 2) ^ ν / Complex.Gamma (ν + 1)))‖ *
          ‖expIPi ν / Complex.sin (Real.pi * ν)‖ *
          ‖((z : ℂ) / 2) ^ w / ((z : ℂ) / 2) ^ ν‖ *
          ‖-(Real.pi : ℂ) / (w * Complex.Gamma w ^ 2)‖
        = (‖besselJ w z / (((z : ℂ) / 2) ^ w / Complex.Gamma (w + 1)) /
            (besselJ ν z / (((z : ℂ) / 2) ^ ν / Complex.Gamma (ν + 1)))‖ *
          ‖expIPi ν / Complex.sin (Real.pi * ν)‖) *
          (‖((z : ℂ) / 2) ^ w / ((z : ℂ) / 2) ^ ν‖ *
          ‖-(Real.pi : ℂ) / (w * Complex.Gamma w ^ 2)‖) := by ring
      _ ≤ (2 * 4) * (Real.pi * Real.exp (-2 * r)) := by
          apply mul_le_mul
          · exact mul_le_mul hqr hE_div_sin (norm_nonneg _) (by norm_num)
          · exact htail
          · positivity
          · norm_num
      _ = 8 * Real.pi * Real.exp (-2 * r) := by ring
  have hzero : Tendsto (fun r : ℝ => 8 * Real.pi * Real.exp (-2 * r)) atTop (nhds 0) := by
    have h1 : Tendsto (fun r : ℝ => -2 * r) atTop atBot := by
      have : (fun r : ℝ => -2 * r) = fun r => r * (-2) := by ext r; ring
      rw [this]
      exact tendsto_id.atTop_mul_const_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (8 * Real.pi)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hzero

lemma part3 {z : ℝ} (hz : 0 < z) {θ : ℝ} (hθ2 : Real.pi / 2 < θ) (hθπ : θ < Real.pi) :
    Tendsto
      (fun r : ℝ => hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z))
      atTop (nhds 1) ∧
    Tendsto
      (fun r : ℝ =>
        hankelH1 (rayOrder r θ) z /
          (2 * (z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1)))
      atTop (nhds 1) := by
  have hθ0 : 0 < θ := by linarith [Real.pi_pos]
  have hlead := tendsto_besselJ_div_lead hz hθ0 hθπ
  have hE := tendsto_expIPi_rayOrder hθ0 hθπ
  have hratio0 := tendsto_expIPi_mul_besselJ_neg_div_besselJ_zero hz hθ2 hθπ
  have hJne : ∀ᶠ r : ℝ in atTop, besselJ (rayOrder r θ) z ≠ 0 := by
    have hqne := hlead.eventually_ne one_ne_zero
    filter_upwards [hqne] with r hr hJ
    rw [hJ, zero_div] at hr
    exact hr rfl
  have h1 : Tendsto
      (fun r : ℝ => hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z))
      atTop (nhds 1) := by
    have ht : Tendsto
        (fun r : ℝ =>
          (1 / (1 - expIPi (rayOrder r θ) ^ 2)) *
            (1 - expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z /
              besselJ (rayOrder r θ) z))
        atTop (nhds 1) := by
      have hden : Tendsto (fun r : ℝ => 1 - expIPi (rayOrder r θ) ^ 2) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (hE.pow 2)
      have hA : Tendsto (fun r : ℝ => 1 / (1 - expIPi (rayOrder r θ) ^ 2)) atTop (nhds 1) := by
        simpa [one_div] using hden.inv₀ one_ne_zero
      have hB : Tendsto
          (fun r : ℝ => 1 - expIPi (rayOrder r θ) * besselJ (-rayOrder r θ) z /
            besselJ (rayOrder r θ) z) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hratio0
      simpa using hA.mul hB
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hJne] with r hr0 hJr
    exact (hankelH1_div_two_besselJ (one_sub_expIPi_sq_ne_zero hr0 hθ0 hθπ) hJr).symm
  refine ⟨h1, ?_⟩
  have h2 : Tendsto
      (fun r : ℝ =>
        (hankelH1 (rayOrder r θ) z / (2 * besselJ (rayOrder r θ) z)) *
          (besselJ (rayOrder r θ) z /
            ((z / 2 : ℂ) ^ (rayOrder r θ) / Complex.Gamma (rayOrder r θ + 1))))
      atTop (nhds 1) := by
    simpa using h1.mul hlead
  refine h2.congr' ?_
  filter_upwards [hJne] with r hJr
  field_simp [hJr]

end OMA.P_mo_357204

theorem OMA.solution : type_of% @OMA.S_mo_357204.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz θ hθ0 hθπ
    exact OMA.P_mo_357204.tendsto_besselJ_div_lead hz hθ0 hθπ
  · intro z hz θ hθ0 hθ2
    exact OMA.P_mo_357204.part2 hz hθ0 hθ2
  · intro z hz θ hθ2 hθπ
    exact OMA.P_mo_357204.part3 hz hθ2 hθπ

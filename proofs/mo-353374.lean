import OMAStatements.S_mo_353374

open OMA.S_mo_353374

theorem OMA.solution : type_of% @OMA.S_mo_353374.main := by
  intro Ω _ μ _ X p r hp hpr C hC hind f hf hI
  classical
  have hr : 0 < r := lt_trans hp hpr
  have h1p : 0 < 1 / p := by positivity
  have h1rp : 1 < r / p := (one_lt_div hp).mpr hpr
  set I : ENNReal := ∫⁻ ω, (ENNReal.ofReal |f ω|) ^ r ∂μ
  let A : ℕ → Set Ω := fun n => {ω | (2 : ℝ) ^ n ≤ |f ω|}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const hf.abs
  let g : ℕ → Ω → ℝ := fun n =>
    match n with
    | 0 => Set.indicator Set.univ (fun _ => (1 : ℝ))
    | k + 1 => fun ω => (2 : ℝ) ^ (k + 1) * Set.indicator (A k) (fun _ => (1 : ℝ)) ω
  have hpw : ∀ ω, ENNReal.ofReal |f ω| ≤ ∑' n, ENNReal.ofReal |g n ω| := by
    intro ω
    by_cases hle : |f ω| ≤ 1
    · refine le_trans ?_ (ENNReal.le_tsum 0)
      apply ENNReal.ofReal_le_ofReal
      simp [g, hle]
    · push_neg at hle
      have hex : ∃ m : ℕ, |f ω| < (2 : ℝ) ^ m := pow_unbounded_of_one_lt |f ω| (by norm_num)
      let m := Nat.find hex
      have hm_spec : |f ω| < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, pow_zero] at hm_spec
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hω_hi : |f ω| < (2 : ℝ) ^ (k + 1) := by simpa [hk] using hm_spec
      have hω_lo : (2 : ℝ) ^ k ≤ |f ω| := by
        have hmin := Nat.find_min hex (show k < m by omega)
        exact not_lt.mp hmin
      refine le_trans ?_ (ENNReal.le_tsum (k + 1))
      apply ENNReal.ofReal_le_ofReal
      have hmem : ω ∈ A k := hω_lo
      have hgval : g (k + 1) ω = (2 : ℝ) ^ (k + 1) := by
        simp [g, Set.indicator_of_mem hmem]
      rw [hgval, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]
      exact hω_hi.le
  have hsub : X.norm f ≤ ∑' n, X.norm (g n) := X.countable_subadd f g hpw
  have hsplit : ∑' n, X.norm (g n) = X.norm (g 0) + ∑' k, X.norm (g (k + 1)) :=
    tsum_eq_zero_add' ENNReal.summable
  have hg0 : X.norm (g 0) ≠ ⊤ := by
    have h0 : X.norm (g 0) ≤ C * (μ Set.univ) ^ (1 / p) := hind Set.univ MeasurableSet.univ
    rw [MeasureTheory.measure_univ, ENNReal.one_rpow, mul_one] at h0
    exact ne_top_of_le_ne_top hC h0
  set a : ENNReal := (ENNReal.ofReal (2 : ℝ)) ^ (r / p)
  have h2_gt_one : (1 : ENNReal) < ENNReal.ofReal (2 : ℝ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have h2_ne_top : ENNReal.ofReal (2 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha_ne_zero : a ≠ 0 := by
    have h2_ne_zero : ENNReal.ofReal (2 : ℝ) ≠ 0 := (lt_trans zero_lt_one h2_gt_one).ne'
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h2_ne_zero) h2_ne_top).ne'
  have ha_ne_top : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) h2_ne_top
  set q : ENNReal := ENNReal.ofReal (2 : ℝ) * a⁻¹
  have hq_lt_one : q < 1 := by
    have hlt : ENNReal.ofReal (2 : ℝ) < a := by
      calc
        ENNReal.ofReal (2 : ℝ) = (ENNReal.ofReal (2 : ℝ)) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ < (ENNReal.ofReal (2 : ℝ)) ^ (r / p) :=
          ENNReal.rpow_lt_rpow_of_exponent_lt h2_gt_one h2_ne_top h1rp
    calc
      q = ENNReal.ofReal (2 : ℝ) * a⁻¹ := rfl
      _ < a * a⁻¹ := ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ha_ne_top)
        (ENNReal.inv_ne_top.mpr ha_ne_zero) hlt
      _ = 1 := ENNReal.mul_inv_cancel ha_ne_zero ha_ne_top
  have hterm : ∀ k : ℕ, X.norm (g (k + 1)) ≤ (ENNReal.ofReal (2 : ℝ) * C * I ^ (1 / p)) * q ^ k := by
    intro k
    have hscale : X.norm (g (k + 1)) =
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * X.norm (Set.indicator (A k) (fun _ => (1 : ℝ))) := by
      have := X.scale ((2 : ℝ) ^ (k + 1)) (Set.indicator (A k) (fun _ => (1 : ℝ)))
      rw [abs_of_nonneg (by positivity)] at this
      exact this
    have hmarkov : (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r * μ (A k) ≤ I := by
      have hmeas_u : Measurable (fun ω => (ENNReal.ofReal |f ω|) ^ r) :=
        hf.abs.ennreal_ofReal.pow_const r
      have h1 := MeasureTheory.mul_meas_ge_le_lintegral₀ (hmeas_u.aemeasurable (μ := μ))
        ((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r)
      refine le_trans ?_ h1
      gcongr
      intro ω hω
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω) hr.le
    have hmarkov_p : a ^ k * (μ (A k)) ^ (1 / p) ≤ I ^ (1 / p) := by
      have hpow := ENNReal.rpow_le_rpow hmarkov h1p.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ h1p.le] at hpow
      have hcoeff : ((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r) ^ (1 / p) = a ^ k := by
        rw [← ENNReal.rpow_mul, show r * (1 / p) = r / p by ring]
        rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm (k : ℝ),
          ENNReal.rpow_mul, ENNReal.rpow_natCast]
      rw [hcoeff] at hpow
      exact hpow
    have hmu : (μ (A k)) ^ (1 / p) ≤ I ^ (1 / p) * (a⁻¹) ^ k := by
      have hinv : (a ^ k)⁻¹ * (a ^ k * (μ (A k)) ^ (1 / p)) ≤ (a ^ k)⁻¹ * I ^ (1 / p) := by
        gcongr
      have hcan : (a ^ k)⁻¹ * (a ^ k * (μ (A k)) ^ (1 / p)) = (μ (A k)) ^ (1 / p) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero k ha_ne_zero)
          (ENNReal.pow_ne_top ha_ne_top), one_mul]
      rw [hcan, ENNReal.inv_pow, mul_comm] at hinv
      exact hinv
    calc
      X.norm (g (k + 1))
          = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
              X.norm (Set.indicator (A k) (fun _ => (1 : ℝ))) := hscale
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * (C * (μ (A k)) ^ (1 / p)) := by
          gcongr
          exact hind (A k) (hA_meas k)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * (C * (I ^ (1 / p) * (a⁻¹) ^ k)) := by
          gcongr
      _ = (ENNReal.ofReal (2 : ℝ) * C * I ^ (1 / p)) * q ^ k := by
          rw [pow_succ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
          rw [show q ^ k = (ENNReal.ofReal (2 : ℝ)) ^ k * (a⁻¹) ^ k from mul_pow _ _ _]
          ring
  have htail_le : ∑' k, X.norm (g (k + 1)) ≤
      (ENNReal.ofReal (2 : ℝ) * C * I ^ (1 / p)) * ∑' k, q ^ k := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hterm
  have htail_ne_top : ∑' k, X.norm (g (k + 1)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ htail_le
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top h2_ne_top hC
      · exact ENNReal.rpow_ne_top_of_nonneg h1p.le hI
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq_lt_one).ne'
  exact ne_top_of_le_ne_top (by rw [hsplit]; exact ENNReal.add_ne_top.mpr ⟨hg0, htail_ne_top⟩) hsub

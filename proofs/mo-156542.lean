import OMAStatements.S_mo_156542

open MeasureTheory Set
open scoped ENNReal

namespace OMA.W48c

noncomputable def ff (σ : ℝ) : ℝ := Real.log (1 + max 0 σ)
noncomputable def ww (t : ℝ) : ℝ := ff (-Real.log t)
noncomputable def vv : OMA.S_mo_156542.Point 0 → ℝ := fun p => ww p.2

lemma ww_exp (σ : ℝ) : ww (Real.exp (-σ)) = ff σ := by simp [ww, Real.log_exp]

lemma ff_nonneg (σ : ℝ) : 0 ≤ ff σ := Real.log_nonneg (by linarith [le_max_left 0 σ])

lemma ff_mono {a b : ℝ} (h : a ≤ b) : ff a ≤ ff b :=
  Real.log_le_log (by positivity) (by linarith [max_le_max (le_refl (0:ℝ)) h])

lemma ff_of_nonpos {a : ℝ} (h : a ≤ 0) : ff a = 0 := by simp [ff, max_eq_left h]

lemma ff_lip {a b : ℝ} (h : a ≤ b) : ff b - ff a ≤ (b - a) / (1 + max 0 a) := by
  have h1 : 0 < 1 + max 0 a := by positivity
  have h2 : 0 < 1 + max 0 b := by positivity
  unfold ff
  rw [← Real.log_div h2.ne' h1.ne']
  have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have h3 : max 0 b - max 0 a ≤ b - a := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;> linarith
  calc _ ≤ (1 + max 0 b) / (1 + max 0 a) - 1 := this
    _ = (max 0 b - max 0 a) / (1 + max 0 a) := by field_simp; ring
    _ ≤ (b - a) / (1 + max 0 a) := by gcongr

noncomputable def phi (σ : ℝ) : ℝ := if σ < 0 then Real.exp (σ / 2) else 1 / (1 + σ) ^ 2

lemma phi_nonneg (σ : ℝ) : 0 ≤ phi σ := by
  unfold phi; split_ifs with h
  · positivity
  · have : 0 ≤ σ := not_lt.mp h
    positivity

/-- Claim A. -/
lemma claimA (σ τ : ℝ) : (ff σ - ff τ) ^ 2 ≤
    phi σ * ((σ - τ) ^ 2 * (1 + |σ - τ|) ^ 2 * Real.exp (|σ - τ| / 2)) := by
  have hRHS : 0 ≤ phi σ * ((σ - τ) ^ 2 * (1 + |σ - τ|) ^ 2 * Real.exp (|σ - τ| / 2)) := by
    have := phi_nonneg σ; positivity
  rcases le_total τ σ with hst | hst
  · -- τ ≤ σ
    rcases le_or_gt σ 0 with hs | hs
    · rw [ff_of_nonpos hs, ff_of_nonpos (hst.trans hs)]; simpa using hRHS
    · have hl := ff_lip hst
      have hm := ff_mono hst
      have hu : |σ - τ| = σ - τ := abs_of_nonneg (by linarith)
      rw [hu]
      have hphi : phi σ = 1 / (1 + σ) ^ 2 := by simp [phi, not_lt.mpr hs.le]
      rw [hphi]
      set u := σ - τ with hudef
      have hu0 : 0 ≤ u := by linarith
      have hm0 : 0 < 1 + max 0 τ := by positivity
      have hA : (ff σ - ff τ) ^ 2 ≤ (u / (1 + max 0 τ)) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) hl
      have hB : 1 + σ ≤ (1 + max 0 τ) * (1 + u) := by
        have := le_max_right 0 τ; have := le_max_left 0 τ; nlinarith
      have hE : 1 ≤ Real.exp (u / 2) := Real.one_le_exp (by linarith)
      calc (ff σ - ff τ) ^ 2 ≤ (u / (1 + max 0 τ)) ^ 2 := hA
        _ = u ^ 2 / (1 + max 0 τ) ^ 2 := by rw [div_pow]
        _ ≤ u ^ 2 * (1 + u) ^ 2 / (1 + σ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (1 + σ) ^ 2 ≤ ((1 + max 0 τ) * (1 + u)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hB 2
            have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
            nlinarith
        _ ≤ 1 / (1 + σ) ^ 2 * (u ^ 2 * (1 + u) ^ 2 * Real.exp (u / 2)) := by
            rw [one_div, ← div_eq_inv_mul]
            apply div_le_div_of_nonneg_right _ (by positivity)
            have : 0 ≤ u ^ 2 * (1 + u) ^ 2 := by positivity
            nlinarith
  · -- σ ≤ τ
    rcases le_or_gt τ 0 with ht | ht
    · rw [ff_of_nonpos ht, ff_of_nonpos (hst.trans ht)]; simpa using hRHS
    · have hl := ff_lip hst
      have hm := ff_mono hst
      have hu : |σ - τ| = τ - σ := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [hu]
      set a := τ - σ with hadef
      have ha0 : 0 ≤ a := by linarith
      have hsq : (σ - τ) ^ 2 = a ^ 2 := by rw [hadef]; ring
      rw [hsq]
      have hA : (ff σ - ff τ) ^ 2 ≤ (a / (1 + max 0 σ)) ^ 2 := by
        rw [show (ff σ - ff τ) ^ 2 = (ff τ - ff σ) ^ 2 by ring]
        apply pow_le_pow_left₀ (by linarith) hl
      have hE : 1 ≤ Real.exp (a / 2) := Real.one_le_exp (by linarith)
      have h1a : 1 ≤ (1 + a) ^ 2 := by nlinarith
      rcases lt_or_ge σ 0 with hs | hs
      · have hphi : phi σ = Real.exp (σ / 2) := by simp [phi, hs]
        rw [hphi, max_eq_left hs.le] at *
        have hE2 : 1 ≤ Real.exp (σ / 2) * Real.exp (a / 2) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by rw [hadef]; linarith)
        calc (ff σ - ff τ) ^ 2 ≤ (a / (1 + 0)) ^ 2 := hA
          _ = a ^ 2 * 1 * 1 := by ring
          _ ≤ a ^ 2 * (1 + a) ^ 2 * (Real.exp (σ / 2) * Real.exp (a / 2)) := by
              gcongr
          _ = _ := by ring
      · have hphi : phi σ = 1 / (1 + σ) ^ 2 := by simp [phi, not_lt.mpr hs]
        rw [hphi, max_eq_right hs] at *
        calc (ff σ - ff τ) ^ 2 ≤ (a / (1 + σ)) ^ 2 := hA
          _ = 1 / (1 + σ) ^ 2 * (a ^ 2 * 1 * 1) := by field_simp
          _ ≤ 1 / (1 + σ) ^ 2 * (a ^ 2 * (1 + a) ^ 2 * Real.exp (a / 2)) := by
              gcongr


lemma kern {a : ℝ} (ha : 0 < a) :
    a ^ 2 * (1 + a) ^ 2 * Real.exp (a / 2) * (Real.exp a / (Real.exp a - 1) ^ 2) ≤
      (1 + a) ^ 4 * Real.exp (-(a / 2)) := by
  have h1 : a + 1 ≤ Real.exp a := Real.add_one_le_exp a
  have h1' : a + 1 < Real.exp a := Real.add_one_lt_exp ha.ne'
  have h2 : 0 < Real.exp a - 1 := by linarith
  have h3 : a * Real.exp a ≤ (1 + a) * (Real.exp a - 1) := by nlinarith
  have he2 : 0 < Real.exp (a / 2) := Real.exp_pos _
  have hsq : Real.exp (a / 2) * Real.exp (a / 2) = Real.exp a := by
    rw [← Real.exp_add]; ring_nf
  have key : a ^ 2 * (1 + a) ^ 2 * Real.exp (a / 2) * Real.exp a * Real.exp (a / 2) ≤
      (1 + a) ^ 4 * (Real.exp a - 1) ^ 2 := by
    calc a ^ 2 * (1 + a) ^ 2 * Real.exp (a / 2) * Real.exp a * Real.exp (a / 2)
        = (1 + a) ^ 2 * (a * Real.exp a) ^ 2 := by rw [← hsq]; ring
      _ ≤ (1 + a) ^ 2 * ((1 + a) * (Real.exp a - 1)) ^ 2 := by gcongr
      _ = (1 + a) ^ 4 * (Real.exp a - 1) ^ 2 := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) he2]
  exact key

lemma poly_exp {a : ℝ} (ha : 0 ≤ a) :
    (1 + a) ^ 4 * Real.exp (-(a / 2)) ≤ 138240 / (1 + a ^ 2) := by
  have h1 := Real.pow_div_factorial_le_exp (x := (1 + a) / 2) (by positivity) 6
  have h2 : Real.exp ((1 + a) / 2) = Real.exp (1 / 2) * Real.exp (a / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (1 / 2) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h6, h2] at h1
  have he : 0 < Real.exp (a / 2) := Real.exp_pos _
  have h4 : (1 + a) ^ 6 ≤ 138240 * Real.exp (a / 2) := by
    have : ((1 + a) / 2) ^ 6 = (1 + a) ^ 6 / 64 := by ring
    rw [this] at h1
    have : (1 + a) ^ 6 / 64 / 720 ≤ 3 * Real.exp (a / 2) := by nlinarith
    linarith
  have h5 : (1 + a) ^ 4 * (1 + a ^ 2) ≤ (1 + a) ^ 6 := by
    have : 1 + a ^ 2 ≤ (1 + a) ^ 2 := by nlinarith
    calc (1 + a) ^ 4 * (1 + a ^ 2) ≤ (1 + a) ^ 4 * (1 + a) ^ 2 := by gcongr
      _ = (1 + a) ^ 6 := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he (by positivity)]
  linarith

lemma phi_le (σ : ℝ) : phi σ ≤ 9 / (1 + σ ^ 2) := by
  unfold phi
  split_ifs with h
  · have h1 := Real.pow_div_factorial_le_exp (x := -σ / 2) (by linarith) 2
    have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h2] at h1
    have h3 : Real.exp (σ / 2) * Real.exp (-σ / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h4 : Real.exp (σ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h5 : 0 < Real.exp (σ / 2) := Real.exp_pos _
    rw [le_div_iff₀ (by positivity)]
    have : σ ^ 2 ≤ 8 * Real.exp (-σ / 2) := by nlinarith
    nlinarith
  · have h0 : 0 ≤ σ := not_lt.mp h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma kexp_eq (x y : ℝ) (hxy : x < y) :
    Real.exp (-x) * Real.exp (-y) / (Real.exp (-x) - Real.exp (-y)) ^ 2 =
      Real.exp (y - x) / (Real.exp (y - x) - 1) ^ 2 := by
  have h1 : Real.exp (-x) = Real.exp (-y) * Real.exp (y - x) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]
  have h2 : Real.exp (y - x) - 1 ≠ 0 := by
    have := Real.add_one_lt_exp (by linarith : y - x ≠ 0); linarith
  have h3 : Real.exp (-y) ≠ 0 := (Real.exp_pos _).ne'
  have h4 : Real.exp (-y) * Real.exp (y - x) - Real.exp (-y) ≠ 0 := by
    rw [show Real.exp (-y) * Real.exp (y - x) - Real.exp (-y) =
      Real.exp (-y) * (Real.exp (y - x) - 1) by ring]
    exact mul_ne_zero h3 h2
  field_simp

lemma key_ineq (σ τ : ℝ) :
    Real.exp (-σ) * (Real.exp (-τ) * ((ff σ - ff τ) ^ 2 / (Real.exp (-σ) - Real.exp (-τ)) ^ 2)) ≤
      9 / (1 + σ ^ 2) * (138240 / (1 + (σ - τ) ^ 2)) := by
  rcases eq_or_ne σ τ with h | h
  · subst h; simp only [sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, mul_zero]; positivity
  set a := |σ - τ| with hadef
  have ha : 0 < a := abs_pos.mpr (sub_ne_zero.mpr h)
  have hk : Real.exp (-σ) * Real.exp (-τ) / (Real.exp (-σ) - Real.exp (-τ)) ^ 2 =
      Real.exp a / (Real.exp a - 1) ^ 2 := by
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [kexp_eq σ τ h', hadef, abs_sub_comm, abs_of_pos (by linarith)]
    · rw [mul_comm, show (Real.exp (-σ) - Real.exp (-τ)) ^ 2 = (Real.exp (-τ) - Real.exp (-σ)) ^ 2
        by ring, kexp_eq τ σ h', hadef, abs_of_pos (by linarith)]
  have hA := claimA σ τ
  rw [← hadef] at hA
  have ha2 : a ^ 2 = (σ - τ) ^ 2 := sq_abs _
  rw [← ha2] at hA
  have hK := kern ha
  have hP := poly_exp ha.le
  have hφ := phi_le σ
  have hφ0 := phi_nonneg σ
  calc Real.exp (-σ) * (Real.exp (-τ) * ((ff σ - ff τ) ^ 2 / (Real.exp (-σ) - Real.exp (-τ)) ^ 2))
      = (ff σ - ff τ) ^ 2 * (Real.exp (-σ) * Real.exp (-τ) /
          (Real.exp (-σ) - Real.exp (-τ)) ^ 2) := by ring
    _ = (ff σ - ff τ) ^ 2 * (Real.exp a / (Real.exp a - 1) ^ 2) := by rw [hk]
    _ ≤ phi σ * (a ^ 2 * (1 + a) ^ 2 * Real.exp (a / 2)) * (Real.exp a / (Real.exp a - 1) ^ 2) := by
        gcongr
    _ = phi σ * (a ^ 2 * (1 + a) ^ 2 * Real.exp (a / 2) * (Real.exp a / (Real.exp a - 1) ^ 2)) := by
        ring
    _ ≤ phi σ * ((1 + a) ^ 4 * Real.exp (-(a / 2))) := by gcongr
    _ ≤ 9 / (1 + σ ^ 2) * (138240 / (1 + a ^ 2)) := by
        gcongr
    _ = 9 / (1 + σ ^ 2) * (138240 / (1 + (σ - τ) ^ 2)) := by rw [ha2]


lemma cov (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, g t = ∫⁻ σ, ENNReal.ofReal (Real.exp (-σ)) * g (Real.exp (-σ)) := by
  have himg : (fun σ : ℝ => Real.exp (-σ)) '' univ = Ioi 0 := by
    ext t
    simp only [image_univ, mem_range, mem_Ioi]
    constructor
    · rintro ⟨σ, rfl⟩; exact Real.exp_pos _
    · intro ht; exact ⟨-Real.log t, by rw [neg_neg, Real.exp_log ht]⟩
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun σ : ℝ => Real.exp (-σ))
      (Real.exp (-x) * (-1)) univ x :=
    fun x _ => ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have hinj : InjOn (fun σ : ℝ => Real.exp (-σ)) univ := fun a _ b _ hab => by
    simpa using Real.exp_injective hab
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hinj g
  rw [himg, Measure.restrict_univ] at h
  rw [h]
  congr 1; ext σ
  rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]

lemma vol0 : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
  rw [volume_pi, Measure.pi_univ]; simp

lemma fin9 : ∫⁻ σ : ℝ, ENNReal.ofReal (9 / (1 + σ ^ 2)) < ⊤ := by
  simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul 9).lintegral_lt_top

lemma finC : ∫⁻ σ : ℝ, ENNReal.ofReal (138240 / (1 + σ ^ 2)) < ⊤ := by
  simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul 138240).lintegral_lt_top

lemma fin72 : ∫⁻ σ : ℝ, ENNReal.ofReal (72 / (1 + σ ^ 2)) < ⊤ := by
  simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul 72).lintegral_lt_top

lemma energy_lt : OMA.S_mo_156542.verticalEnergy vv < ⊤ := by
  unfold OMA.S_mo_156542.verticalEnergy OMA.S_mo_156542.timeMeasure
  simp only [vv, lintegral_const, vol0, mul_one]
  rw [cov]
  have step : ∀ σ : ℝ, ENNReal.ofReal (Real.exp (-σ)) * ∫⁻ t in Ioi 0,
      ENNReal.ofReal ((ww (Real.exp (-σ)) - ww t) ^ 2 / (Real.exp (-σ) - t) ^ 2) ≤
      ∫⁻ τ, ENNReal.ofReal (9 / (1 + σ ^ 2)) * ENNReal.ofReal (138240 / (1 + (σ - τ) ^ 2)) := by
    intro σ
    rw [cov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro τ
    dsimp only
    rw [ww_exp, ww_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (key_ineq σ τ)
  calc _ ≤ ∫⁻ σ, ∫⁻ τ, ENNReal.ofReal (9 / (1 + σ ^ 2)) *
        ENNReal.ofReal (138240 / (1 + (σ - τ) ^ 2)) := lintegral_mono step
    _ = ∫⁻ σ, ENNReal.ofReal (9 / (1 + σ ^ 2)) *
        ∫⁻ τ, ENNReal.ofReal (138240 / (1 + τ ^ 2)) := by
        congr 1; ext σ
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_sub_left_eq_self (fun u => ENNReal.ofReal (138240 / (1 + u ^ 2))) σ
    _ = (∫⁻ σ, ENNReal.ofReal (9 / (1 + σ ^ 2))) *
        ∫⁻ τ, ENNReal.ofReal (138240 / (1 + τ ^ 2)) := lintegral_mul_const' _ _ finC.ne
    _ < ⊤ := ENNReal.mul_lt_top fin9 finC

lemma ww_meas : Measurable ww := by
  unfold ww ff; fun_prop

lemma vv_meas : Measurable vv := ww_meas.comp measurable_snd

lemma l2_ineq (σ : ℝ) : Real.exp (-σ) * ff σ ^ 2 ≤ 72 / (1 + σ ^ 2) := by
  rcases le_or_gt σ 0 with hs | hs
  · rw [ff_of_nonpos hs]; simp; positivity
  · have h1 : ff σ ≤ σ := by
      unfold ff; rw [max_eq_right hs.le]
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + σ); linarith
    have h2 : ff σ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (ff_nonneg σ) h1 2
    have h3 := Real.pow_div_factorial_le_exp (x := 1 + σ) (by linarith) 4
    have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h4] at h3
    have h5 : Real.exp (1 + σ) = Real.exp 1 * Real.exp σ := Real.exp_add _ _
    have h6 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have h7 : (1 + σ) ^ 4 ≤ 72 * Real.exp σ := by
      rw [h5] at h3
      have : 0 < Real.exp σ := Real.exp_pos _
      nlinarith
    have h8 : σ ^ 2 * (1 + σ ^ 2) ≤ (1 + σ) ^ 4 := by nlinarith
    have he : 0 < Real.exp σ := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_div_iff₀ he (by positivity)]
    have : 0 ≤ ff σ ^ 2 := sq_nonneg _
    nlinarith

lemma vv_int : Integrable (fun p => vv p ^ 2) (OMA.S_mo_156542.halfMeasure 0) := by
  refine ⟨(vv_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral OMA.S_mo_156542.halfMeasure OMA.S_mo_156542.timeMeasure
  rw [lintegral_prod _ (vv_meas.pow_const 2).enorm.aemeasurable]
  simp only [vv, lintegral_const, vol0, mul_one]
  rw [cov]
  calc _ ≤ ∫⁻ σ : ℝ, ENNReal.ofReal (72 / (1 + σ ^ 2)) := by
        apply lintegral_mono
        intro σ
        dsimp only
        rw [ww_exp, Real.enorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (l2_ineq σ)
    _ < ⊤ := fin72

lemma no_trace (b : OMA.S_mo_156542.Horizontal 0 → ℝ) : ¬ OMA.S_mo_156542.HasTrace vv b := by
  intro h
  obtain ⟨δ, hδ, hae⟩ := h univ isCompact_univ 1 one_pos
  set x0 : Fin 0 → ℝ := fun i => i.elim0
  have hx : ∀ x : Fin 0 → ℝ, x = x0 := fun x => funext (fun i => i.elim0)
  have hint : ∀ t, ∫⁻ x in univ, ENNReal.ofReal ((vv (x, t) - b x) ^ 2) ∂volume =
      ENNReal.ofReal ((ww t - b x0) ^ 2) := by
    intro t
    rw [Measure.restrict_univ]
    have : (fun x : Fin 0 → ℝ => ENNReal.ofReal ((vv (x, t) - b x) ^ 2)) =
        fun _ => ENNReal.ofReal ((ww t - b x0) ^ 2) := by
      funext x; rw [hx x]; rfl
    rw [this, lintegral_const, vol0, mul_one]
  set B := b x0
  set M := |B| + 1
  set t0 := min δ (Real.exp (-Real.exp M))
  have ht0 : 0 < t0 := lt_min hδ (Real.exp_pos _)
  have hbad : ∀ t ∈ Ioo 0 t0, 1 ≤ (ww t - B) ^ 2 := by
    intro t ht
    have ht1 : t < Real.exp (-Real.exp M) := ht.2.trans_le (min_le_right _ _)
    have hlog : Real.log t < -Real.exp M := by
      rw [Real.log_lt_iff_lt_exp ht.1]; exact ht1
    have hpos : 0 < -Real.log t := by linarith [Real.exp_pos M]
    have hw : M < ww t := by
      unfold ww ff
      rw [max_eq_right hpos.le, Real.lt_log_iff_exp_lt (by linarith)]
      linarith
    have : 1 < ww t - B := by have := le_abs_self B; linarith
    nlinarith
  rw [ae_restrict_iff' measurableSet_Ioo] at hae
  have hnot : ∀ᵐ t ∂volume, t ∉ Ioo 0 t0 := by
    filter_upwards [hae] with t ht ht'
    have h1 := ht ⟨ht'.1, ht'.2.trans_le (min_le_left _ _)⟩
    rw [hint t, ENNReal.ofReal_lt_one] at h1
    linarith [hbad t ht']
  rw [ae_iff] at hnot
  simp only [not_not, setOf_mem_eq, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hnot
  linarith

end OMA.W48c

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156542.main) := by
  intro h
  obtain ⟨g, b, -, -, -, htr, -⟩ :=
    h 0 OMA.W48c.vv OMA.W48c.vv_meas OMA.W48c.vv_int OMA.W48c.energy_lt
  exact OMA.W48c.no_trace b htr

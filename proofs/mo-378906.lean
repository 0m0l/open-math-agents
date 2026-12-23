import OMAStatements.S_mo_378906

open MeasureTheory Set Real

private abbrev I01 : Set ℝ := Icc 0 1
private noncomputable def μ : Measure ℝ := volume.restrict I01
private noncomputable def cl (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma μ_univ : μ univ = 1 := by simp [μ, I01, Real.volume_Icc]
private instance : IsFiniteMeasure μ := ⟨by rw [μ_univ]; exact ENNReal.one_lt_top⟩

private lemma int_eq (φ : ℝ → ℝ) : ∫ x, φ x ∂μ = ∫ x in (0 : ℝ)..1, φ x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]; rfl

private lemma cl_mem (x : ℝ) : cl x ∈ I01 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma cl_eq {x : ℝ} (hx : x ∈ I01) : cl x = x := by
  simp [cl, min_eq_right hx.2, max_eq_right hx.1]
private lemma cl_mono : Monotone cl := fun _ _ h => max_le_max_left 0 (min_le_min_left 1 h)

private lemma exp_gap {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : b - a ≤ b * exp b - a * exp a := by
  have := one_le_exp ha
  have := exp_le_exp.mpr hab
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378906.main) := by
  rintro ⟨f, g, hfm, hgm, hf0, hg0, _, _, heq1, heq2⟩
  let u : ℝ → ℝ := f ∘ cl
  let v : ℝ → ℝ := g ∘ cl
  have hum : Monotone u := fun _ _ h => hfm (cl_mem _) (cl_mem _) (cl_mono h)
  have hvm : Monotone v := fun _ _ h => hgm (cl_mem _) (cl_mem _) (cl_mono h)
  have hub : ∀ x, 0 ≤ u x ∧ u x ≤ f 1 := fun x =>
    ⟨hf0 ▸ hfm ⟨le_rfl, zero_le_one⟩ (cl_mem x) (cl_mem x).1,
     hfm (cl_mem x) ⟨zero_le_one, le_rfl⟩ (cl_mem x).2⟩
  have hvb : ∀ y, 1 ≤ v y ∧ v y ≤ g 1 := fun y =>
    ⟨hg0 ▸ hgm ⟨le_rfl, zero_le_one⟩ (cl_mem y) (cl_mem y).1,
     hgm (cl_mem y) ⟨zero_le_one, le_rfl⟩ (cl_mem y).2⟩
  have hvp : ∀ y, 0 < v y := fun y => by linarith [(hvb y).1]
  have hg1 : 0 < g 1 := by linarith [(hvb 1).1, (hvb 1).2]
  have hf1 : 0 ≤ f 1 := by linarith [(hub 0).1, (hub 0).2]
  have h1 : ∀ x ∈ I01, ∫ y, 1 / v y * exp (u x / v y) * (x + u x / v y - u x) ∂μ = 0 := fun x hx => by
    rw [int_eq]
    exact (intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le zero_le_one] at hy; simp [u, v, cl_eq hx, cl_eq hy]).trans (heq1 x hx)
  have h2 : ∀ y ∈ I01, ∫ x, u x / v y ^ 2 * exp (u x / v y) * (y + u x / v y - u x) ∂μ = 0 := fun y hy => by
    rw [int_eq]
    exact (intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx; simp [u, v, cl_eq hx, cl_eq hy]).trans (heq2 y hy)
  have hlt : u (1 / 4) < u (1 / 2) := by
    refine lt_of_le_of_ne (hum (by norm_num)) fun heq => ?_
    set a := u (1 / 4)
    have ha : 0 ≤ a := (hub _).1
    let φ (t y : ℝ) := 1 / v y * exp (a / v y) * (t + a / v y - a)
    have hint : ∀ t ∈ I01, Integrable (φ t) μ := fun t ht =>
      Integrable.of_bound (by have := hvm.measurable; fun_prop) (exp a * (1 + 2 * a)) (.of_forall fun y => by
        have h1g : 1 / v y ≤ 1 := (div_le_one (hvp y)).mpr (hvb y).1
        have hag : a / v y ≤ a := div_le_self ha (hvb y).1
        have hnn : 0 ≤ a / v y := div_nonneg ha (hvp y).le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg zero_le_one (hvp y).le),
          abs_of_nonneg (exp_nonneg _)]
        exact mul_le_mul (by simpa using mul_le_mul h1g (exp_le_exp.mpr hag) (exp_nonneg _) zero_le_one)
          (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (abs_nonneg _) (exp_nonneg _))
    have h14 : (1 / 4 : ℝ) ∈ I01 := ⟨by norm_num, by norm_num⟩
    have h12 : (1 / 2 : ℝ) ∈ I01 := ⟨by norm_num, by norm_num⟩
    have hsub : ∫ y, (φ (1 / 2) y - φ (1 / 4) y) ∂μ = 0 := by
      rw [integral_sub (hint _ h12) (hint _ h14),
        show ∫ y, φ (1 / 2) y ∂μ = 0 by simpa [φ, a, heq] using h1 _ h12,
        h1 _ h14, sub_self]
    have hmono := integral_mono (integrable_const (1 / (4 * g 1))) ((hint _ h12).sub (hint _ h14)) fun y => by
      have : φ (1 / 2) y - φ (1 / 4) y = 1 / v y * exp (a / v y) * (1 / 4) := by simp [φ]; ring
      change 1 / (4 * g 1) ≤ φ (1 / 2) y - φ (1 / 4) y; rw [this]
      have hinv : 1 / (4 * g 1) ≤ (1 / v y) * (1 / 4) := by
        have := one_div_le_one_div_of_le (hvp y) (hvb y).2
        linarith [show 1 / (4 * g 1) = (1 / g 1) * (1 / 4) by ring]
      have hexp : 1 ≤ exp (a / v y) := one_le_exp (div_nonneg ha (hvp y).le)
      nlinarith [div_nonneg zero_le_one (hvp y).le]
    simp only [Pi.sub_apply] at hmono
    rw [hsub, integral_const, Measure.real, μ_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hmono
    have : 0 < 1 / (4 * g 1) := by positivity
    linarith
  let h (x y : ℝ) := u x / v y * exp (u x / v y)
  have hhb : ∀ x y, 0 ≤ h x y ∧ h x y ≤ f 1 * exp (f 1) := fun x y => by
    have hnn : 0 ≤ u x / v y := div_nonneg (hub x).1 (hvp y).le
    have hle : u x / v y ≤ f 1 := (div_le_self (hub x).1 (hvb y).1).trans (hub x).2
    exact ⟨mul_nonneg hnn (exp_nonneg _), mul_le_mul hle (exp_le_exp.mpr hle) (exp_nonneg _) hf1⟩
  let F (t : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := h p.1 p.2 * (t p + u p.1 / v p.2 - u p.1)
  have hF_int : ∀ {t : ℝ × ℝ → ℝ}, Measurable t → (∀ p, t p ∈ I01) → Integrable (F t) (μ.prod μ) :=
    fun hm ht => Integrable.of_bound (by have := hum.measurable; have := hvm.measurable; fun_prop)
      (f 1 * exp (f 1) * (1 + 2 * f 1)) (.of_forall fun p => by
        have hb := hhb p.1 p.2
        have hnn : 0 ≤ u p.1 / v p.2 := div_nonneg (hub p.1).1 (hvp p.2).le
        have hle : u p.1 / v p.2 ≤ f 1 := (div_le_self (hub p.1).1 (hvb p.2).1).trans (hub p.1).2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
        exact mul_le_mul hb.2 (abs_le.mpr ⟨by linarith [(ht p).1, (hub p.1).2], by linarith [(ht p).2, (hub p.1).1]⟩)
          (abs_nonneg _) (mul_nonneg hf1 (exp_nonneg _)))
  have hF1 : Integrable (F fun p => cl p.1) (μ.prod μ) :=
    hF_int (cl_mono.measurable.comp measurable_fst) fun p => cl_mem p.1
  have hF2 : Integrable (F fun p => cl p.2) (μ.prod μ) :=
    hF_int (cl_mono.measurable.comp measurable_snd) fun p => cl_mem p.2
  have hIF1 : ∫ p, F (fun p => cl p.1) p ∂(μ.prod μ) = 0 := by
    rw [integral_prod _ hF1]
    have hae : ∀ᵐ x ∂μ, ∫ y, F (fun p => cl p.1) (x, y) ∂μ = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have : (fun y => F (fun p => cl p.1) (x, y)) =
          fun y => u x * (1 / v y * exp (u x / v y) * (x + u x / v y - u x)) := by
        ext y; simp [F, h, cl_eq hx]; ring
      rw [this, integral_const_mul, h1 x hx, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hIF2 : ∫ p, F (fun p => cl p.2) p ∂(μ.prod μ) = 0 := by
    rw [integral_prod_symm _ hF2]
    have hae : ∀ᵐ y ∂μ, ∫ x, F (fun p => cl p.2) (x, y) ∂μ = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have : (fun x => F (fun p => cl p.2) (x, y)) =
          fun x => v y * (u x / v y ^ 2 * exp (u x / v y) * (y + u x / v y - u x)) := by
        ext x; simp [F, h, cl_eq hy]; field_simp [(hvp y).ne']
      rw [this, integral_const_mul, h2 y hy, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  let K (p : ℝ × ℝ) := h p.1 p.2 * (cl p.1 - cl p.2)
  have hKeq : K = fun p => F (fun q => cl q.1) p - F (fun q => cl q.2) p := by ext p; simp [K, F]; ring
  have hKint : Integrable K (μ.prod μ) := hKeq ▸ hF1.sub hF2
  have hIK : ∫ p, K p ∂(μ.prod μ) = 0 := by rw [hKeq, integral_sub hF1 hF2, hIF1, hIF2, sub_self]
  have hsw : MeasurePreserving MeasurableEquiv.prodComm (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hKsint : Integrable (fun p : ℝ × ℝ => K p.swap) (μ.prod μ) :=
    (hsw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hKint
  have hIKs : ∫ p, K p.swap ∂(μ.prod μ) = 0 := by
    change ∫ p, K (MeasurableEquiv.prodComm p) ∂(μ.prod μ) = 0
    rw [hsw.integral_comp', hIK]
  let G (p : ℝ × ℝ) := (h p.1 p.2 - h p.2 p.1) * (cl p.1 - cl p.2)
  have hGeq : G = fun p => K p + K p.swap := by ext p; simp [G, K]; ring
  have hGint : Integrable G (μ.prod μ) := hGeq ▸ hKint.add hKsint
  have hIG : ∫ p, G p ∂(μ.prod μ) = 0 := by rw [hGeq, integral_add hKint hKsint, hIK, hIKs, add_zero]
  have hh_le : ∀ x y : ℝ, x ≤ y → h x y ≤ h y x := fun x y hxy => by
    have h1 : u x / v y ≤ u y / v x :=
      (div_le_div_of_nonneg_right (hum hxy) (hvp _).le).trans
        (div_le_div_of_nonneg_left (hub _).1 (hvp _) (hvm hxy))
    have := exp_gap (div_nonneg (hub _).1 (hvp _).le) h1
    dsimp [h]; linarith
  have hGnn : ∀ p, 0 ≤ G p := fun p => by
    rcases le_total p.1 p.2 with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hh_le _ _ hle)) (sub_nonpos.mpr (cl_mono hle))
    · exact mul_nonneg (sub_nonneg.mpr (hh_le _ _ hle)) (sub_nonneg.mpr (cl_mono hle))
  let R : Set (ℝ × ℝ) := Icc (1 / 2) 1 ×ˢ Icc 0 (1 / 4)
  let δ : ℝ := (u (1 / 2) - u (1 / 4)) / g 1
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hg1
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hGge : ∀ p, R.indicator (fun _ => δ / 4) p ≤ G p := fun p => by
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp]
      rcases hp with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
      have hc : (1 / 4 : ℝ) ≤ cl p.1 - cl p.2 := by
        rw [cl_eq ⟨by linarith, ha2⟩, cl_eq ⟨hb1, by linarith⟩]; linarith
      have hgap : δ ≤ u p.1 / v p.2 - u p.2 / v p.1 := by
        have h1 : u p.1 / v p.1 ≤ u p.1 / v p.2 :=
          div_le_div_of_nonneg_left (hub _).1 (hvp _) (hvm (by linarith))
        have h2 : δ ≤ (u p.1 - u p.2) / v p.1 :=
          (div_le_div_of_nonneg_left (sub_nonneg.mpr hlt.le) (hvp _) (hvb _).2).trans
            (div_le_div_of_nonneg_right (by linarith [hum ha1, hum hb2]) (hvp _).le)
        rw [sub_div] at h2; linarith
      have hhh : δ ≤ h p.1 p.2 - h p.2 p.1 :=
        hgap.trans (exp_gap (div_nonneg (hub _).1 (hvp _).le) (by linarith))
      dsimp [G]; nlinarith
    · rw [indicator_of_notMem hp]; exact hGnn p
  have hm := integral_mono ((integrable_const (δ / 4)).indicator hRm) hGint hGge
  rw [hIG, integral_indicator hRm, setIntegral_const, Measure.real, Measure.prod_prod] at hm
  have hμ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Icc a b) = ENNReal.ofReal (b - a) := fun a b ha hab hb => by
    simp [μ, I01, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, max_eq_left ha, min_eq_left hb,
      Real.volume_Icc]
  rw [hμ (1 / 2) 1 (by norm_num) (by norm_num) le_rfl, hμ 0 (1 / 4) le_rfl (by norm_num) (by norm_num),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul] at hm
  linarith

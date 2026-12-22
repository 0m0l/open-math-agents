import OMAStatements.S_mo_232186

open OMA.S_mo_232186 Complex MeasureTheory Set Filter Topology

/-- direction `e^{iα}` -/
noncomputable def om (α : ℝ) : ℂ := Complex.exp ((α : ℂ) * Complex.I)

/-- `w = -μ = 1 - s e^{iα}` -/
noncomputable def wv (α s : ℝ) : ℂ := 1 - (s : ℂ) * om α

/-- `e^{-tμ} (-μ)^{-x}` -/
noncomputable def Fn (t x α s : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α)) * (wv α s) ^ (-(x : ℂ))

lemma om_re (α : ℝ) : (om α).re = Real.cos α := by
  simp [om, Complex.exp_ofReal_mul_I_re]

lemma om_im (α : ℝ) : (om α).im = Real.sin α := by
  simp [om, Complex.exp_ofReal_mul_I_im]

lemma norm_om (α : ℝ) : ‖om α‖ = 1 := by
  simp [om, Complex.norm_exp_ofReal_mul_I]

lemma wv_re (α s : ℝ) : (wv α s).re = 1 - s * Real.cos α := by
  simp [wv, om_re]

lemma wv_im (α s : ℝ) : (wv α s).im = -(s * Real.sin α) := by
  simp [wv, om_im]

lemma wv_normSq (α s : ℝ) : Complex.normSq (wv α s) = 1 - 2 * s * Real.cos α + s ^ 2 := by
  rw [Complex.normSq_apply, wv_re, wv_im]
  nlinarith [Real.sin_sq_add_cos_sq α]

lemma wv_slit {α s : ℝ} (hα : 0 < α) (hα2 : α < Real.pi) (hs : 0 < s) : wv α s ∈ slitPlane := by
  right
  rw [wv_im]
  have := Real.sin_pos_of_pos_of_lt_pi hα hα2
  have : 0 < s * Real.sin α := mul_pos hs this
  linarith

lemma norm_wv_sq (α s : ℝ) : ‖wv α s‖ ^ 2 = 1 - 2 * s * Real.cos α + s ^ 2 := by
  rw [Complex.sq_norm, wv_normSq]

lemma sin_le_norm_wv {α : ℝ} (_hα : 0 ≤ Real.sin α) (s : ℝ) : Real.sin α ≤ ‖wv α s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_wv_sq]
  nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (s - Real.cos α)]

lemma abs_sub_le_norm_wv {α s : ℝ} (hs : 0 ≤ s) (hα : Real.cos α ≤ 1) : |s - 1| ≤ ‖wv α s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_wv_sq, sq_abs]
  nlinarith [mul_nonneg hs (sub_nonneg.2 hα)]

lemma norm_wv_le (α : ℝ) {s : ℝ} (hs : 0 ≤ s) : ‖wv α s‖ ≤ 1 + s := by
  calc ‖wv α s‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * om α‖ := by
        unfold wv; exact norm_sub_le _ _
    _ = 1 + s := by simp [norm_om, abs_of_nonneg hs]

lemma norm_Fn (t x α s : ℝ) (hw : wv α s ≠ 0) :
    ‖Fn t x α s‖ = Real.exp (t - t * s * Real.cos α) * ‖wv α s‖ ^ (-x) := by
  unfold Fn
  rw [norm_mul, Complex.norm_exp]
  congr 1
  · congr 1
    simp [om_re]
    ring
  · rw [Complex.norm_cpow_of_ne_zero hw]
    simp

lemma rpow_norm_le {w : ℂ} {σ s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hs : 0 ≤ s)
    (h1 : σ ≤ ‖w‖) (h2 : ‖w‖ ≤ 1 + s) (y : ℝ) :
    ‖w‖ ^ y ≤ σ ^ (-|y|) * (1 + s) ^ |y| := by
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hσ0 h1
  have hone : (1:ℝ) ≤ (1 + s) ^ |y| := Real.one_le_rpow (by linarith) (abs_nonneg y)
  have hσge : (1:ℝ) ≤ σ ^ (-|y|) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ0 hσ1 (by linarith [abs_nonneg y])
  rcases le_or_gt 0 y with hy | hy
  · calc ‖w‖ ^ y ≤ (1 + s) ^ y := Real.rpow_le_rpow hw0.le h2 hy
      _ = (1 + s) ^ |y| := by rw [abs_of_nonneg hy]
      _ ≤ σ ^ (-|y|) * (1 + s) ^ |y| := by nlinarith
  · calc ‖w‖ ^ y ≤ σ ^ y := Real.rpow_le_rpow_of_nonpos hσ0 h1 hy.le
      _ = σ ^ (-|y|) := by rw [abs_of_neg hy, neg_neg]
      _ ≤ σ ^ (-|y|) * (1 + s) ^ |y| := by nlinarith

lemma int_poly_exp (r β : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ => Real.exp (-β * s) * (1 + s) ^ r) (Ioi 0) := by
  have hcont : ContinuousOn (fun s : ℝ => Real.exp (-β * s) * (1 + s) ^ r) (Ici 0) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    refine ContinuousOn.rpow_const (by fun_prop) ?_
    intro s hs
    left
    have : (0 : ℝ) ≤ s := hs
    linarith
  refine integrable_of_isBigO_exp_neg (b := β / 2) (by linarith) hcont ?_
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (β / 2) (by linarith)
  have h2 : Tendsto (fun s : ℝ => (1 + s) ^ r * Real.exp (-(β / 2) * (1 + s))) atTop (𝓝 0) :=
    h1.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have h3 := (h2.mul_const (Real.exp (β / 2))).isBigO_one ℝ
  have h4 := h3.mul (Asymptotics.isBigO_refl (fun s : ℝ => Real.exp (-(β / 2) * s)) atTop)
  simp only [one_mul] at h4
  refine h4.congr_left (fun s => ?_)
  show (1 + s) ^ r * Real.exp (-(β / 2) * (1 + s)) * Real.exp (β / 2) * Real.exp (-(β / 2) * s)
    = Real.exp (-β * s) * (1 + s) ^ r
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  rw [mul_comm]
  congr 2
  ring

noncomputable def Bn (t x α s : ℝ) : ℂ := Fn t x α s * om α

lemma norm_eexp (t α s : ℝ) :
    ‖Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α))‖ = Real.exp (t - t * s * Real.cos α) := by
  rw [Complex.norm_exp]
  congr 1
  simp [om_re]
  ring

lemma wv_ne_zero {α : ℝ} (hα : 0 < Real.sin α) (s : ℝ) : wv α s ≠ 0 := by
  intro h
  have := sin_le_norm_wv hα.le s
  rw [h, norm_zero] at this
  linarith

lemma rpow_norm_le' {w : ℂ} {σ s : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hs : 0 ≤ s)
    (h1 : σ ≤ ‖w‖) (h2 : ‖w‖ ≤ 1 + s) (y N : ℝ) (hy : |y| ≤ N) :
    ‖w‖ ^ y ≤ σ ^ (-N) * (1 + s) ^ N := by
  refine (rpow_norm_le hσ0 hσ1 hs h1 h2 y).trans ?_
  have h3 : σ ^ (-|y|) ≤ σ ^ (-N) := Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1 (by linarith)
  have h4 : (1 + s) ^ |y| ≤ (1 + s) ^ N :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hy
  have h5 : 0 ≤ σ ^ (-|y|) := Real.rpow_nonneg hσ0.le _
  have h6 : 0 ≤ (1 + s) ^ N := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul h3 h4 (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hσ0.le _)

lemma norm_Bn_le (t x : ℝ) {α σ c1 : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ Real.sin α) (hc : c1 ≤ Real.cos α)
    (hsin1 : Real.sin α ≤ 1) {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖Bn t x α s‖ ≤ Real.exp t * (Real.exp (-(t * c1) * s) * (σ ^ (-|x|) * (1 + s) ^ |x|)) := by
  have hw0 : wv α s ≠ 0 := wv_ne_zero (lt_of_lt_of_le hσ0 hσ) s
  unfold Bn
  rw [norm_mul, norm_om, mul_one, norm_Fn t x α s hw0]
  have h1 : ‖wv α s‖ ^ (-x) ≤ σ ^ (-|x|) * (1 + s) ^ |x| := by
    refine rpow_norm_le' hσ0 (hσ.trans hsin1) hs (hσ.trans (sin_le_norm_wv (hσ0.le.trans hσ) s))
      (norm_wv_le α hs) (-x) |x| (by rw [abs_neg])
  have h2 : Real.exp (t - t * s * Real.cos α) ≤ Real.exp t * Real.exp (-(t * c1) * s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (mul_nonneg ht hs) (sub_nonneg.2 hc)]
  calc Real.exp (t - t * s * Real.cos α) * ‖wv α s‖ ^ (-x)
      ≤ (Real.exp t * Real.exp (-(t * c1) * s)) * (σ ^ (-|x|) * (1 + s) ^ |x|) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    _ = _ := by ring

lemma continuousOn_wpow (α : ℝ) (hα : 0 < α) (hα2 : α < Real.pi) (y : ℂ) :
    ContinuousOn (fun s : ℝ => (wv α s) ^ y) (Ioi 0) := by
  refine ContinuousOn.cpow_const ?_ (fun s hs => wv_slit hα hα2 hs)
  unfold wv
  fun_prop

lemma continuousOn_Bn (t x α : ℝ) (hα : 0 < α) (hα2 : α < Real.pi) :
    ContinuousOn (fun s : ℝ => Bn t x α s) (Ioi 0) := by
  have := continuousOn_wpow α hα hα2 (-(x : ℂ))
  unfold Bn Fn
  fun_prop

lemma tendsto_poly_exp (r β : ℝ) (hβ : 0 < β) :
    Tendsto (fun s : ℝ => Real.exp (-β * s) * (1 + s) ^ r) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r β hβ
  have h2 : Tendsto (fun s : ℝ => (1 + s) ^ r * Real.exp (-β * (1 + s))) atTop (𝓝 0) :=
    h1.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have h3 := h2.mul_const (Real.exp β)
  simp only [zero_mul] at h3
  refine h3.congr (fun s => ?_)
  rw [mul_assoc, ← Real.exp_add, mul_comm]
  congr 2
  ring

noncomputable def Ed (t x α s : ℝ) : ℂ :=
  (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α)) * (-(t : ℂ) * ((s : ℂ) * (Complex.I * om α)))
      * (wv α s) ^ (-(x : ℂ))
    + Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α))
      * ((-(x : ℂ)) * (wv α s) ^ (-(x : ℂ) - 1) * (-((s : ℂ) * (Complex.I * om α))))) * om α
  + Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α)) * (wv α s) ^ (-(x : ℂ)) * (Complex.I * om α)

noncomputable def Kn (t x α s : ℝ) : ℂ := Complex.I * (s : ℂ) * om α * Fn t x α s

lemma hasDerivAt_om (α : ℝ) : HasDerivAt om (Complex.I * om α) α := by
  have h := ((hasDerivAt_id' α).ofReal_comp.mul_const Complex.I).cexp
  unfold om
  convert h using 1
  simp
  ring

lemma hasDerivAt_Bn (t x : ℝ) {α s : ℝ} (hα : 0 < α) (hα2 : α < Real.pi) (hs : 0 < s) :
    HasDerivAt (fun a : ℝ => Bn t x a s) (Ed t x α s) α := by
  have ho := hasDerivAt_om α
  have hmu : HasDerivAt (fun a : ℝ => (-1 : ℂ) + (s : ℂ) * om a)
      ((s : ℂ) * (Complex.I * om α)) α :=
    (ho.const_mul (s : ℂ)).const_add (-1)
  have he : HasDerivAt (fun a : ℝ => Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om a)))
      (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α)) * (-(t : ℂ) * ((s : ℂ) * (Complex.I * om α)))) α :=
    (hmu.const_mul (-(t : ℂ))).cexp
  have hw : HasDerivAt (fun a : ℝ => wv a s) (-((s : ℂ) * (Complex.I * om α))) α := by
    have := (ho.const_mul (s : ℂ)).const_sub (1 : ℂ)
    exact this
  have hp : HasDerivAt (fun a : ℝ => (wv a s) ^ (-(x : ℂ)))
      ((-(x : ℂ)) * (wv α s) ^ (-(x : ℂ) - 1) * (-((s : ℂ) * (Complex.I * om α)))) α :=
    by
      have hc := (Complex.hasStrictDerivAt_cpow_const (c := -(x : ℂ)) (wv_slit hα hα2 hs)).hasDerivAt
      have hh := hc.comp α hw
      exact hh
  have := (he.mul hp).mul ho
  exact this

lemma hasDerivAt_Kn (t x : ℝ) {α s : ℝ} (hα : 0 < α) (hα2 : α < Real.pi) (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => Kn t x α r) (Ed t x α s) s := by
  have hmu : HasDerivAt (fun r : ℝ => (-1 : ℂ) + (r : ℂ) * om α) (om α) s := by
    have := ((hasDerivAt_id s).ofReal_comp.mul_const (om α)).const_add (-1 : ℂ)
    simpa using this
  have he : HasDerivAt (fun r : ℝ => Complex.exp (-(t : ℂ) * (-1 + (r : ℂ) * om α)))
      (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α)) * (-(t : ℂ) * om α)) s :=
    (hmu.const_mul (-(t : ℂ))).cexp
  have hw : HasDerivAt (fun r : ℝ => wv α r) (-(om α)) s := by
    have := ((hasDerivAt_id s).ofReal_comp.mul_const (om α)).const_sub (1 : ℂ)
    simpa [wv] using this
  have hp : HasDerivAt (fun r : ℝ => (wv α r) ^ (-(x : ℂ)))
      ((-(x : ℂ)) * (wv α s) ^ (-(x : ℂ) - 1) * (-(om α))) s :=
    (Complex.hasStrictDerivAt_cpow_const (c := -(x : ℂ)) (wv_slit hα hα2 hs)).hasDerivAt.comp s hw
  have hI : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ) * om α) (Complex.I * om α) s := by
    have := (((hasDerivAt_id s).ofReal_comp.const_mul Complex.I).mul_const (om α))
    simpa using this
  have := hI.mul (he.mul hp)
  have h2 := this.congr_deriv (g' := Ed t x α s) (by
    simp only [Pi.mul_apply]
    unfold Ed
    ring)
  exact h2

lemma norm_wpow (w : ℂ) (hw : w ≠ 0) (y : ℝ) : ‖w ^ (y : ℂ)‖ = ‖w‖ ^ y := by
  rw [Complex.norm_cpow_of_ne_zero hw]
  simp

lemma norm_Ed_le (t x : ℝ) {α σ c1 : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ Real.sin α) (hc : c1 ≤ Real.cos α)
    (hsin1 : Real.sin α ≤ 1) {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖Ed t x α s‖ ≤ Real.exp t * σ ^ (-(|x| + 1)) * (1 + t + |x|) *
      (Real.exp (-(t * c1) * s) * (1 + s) ^ (|x| + 1 + 1)) := by
  have hw0 : wv α s ≠ 0 := wv_ne_zero (lt_of_lt_of_le hσ0 hσ) s
  have hσ1 : σ ≤ 1 := hσ.trans hsin1
  have hlow : σ ≤ ‖wv α s‖ := hσ.trans (sin_le_norm_wv (hσ0.le.trans hσ) s)
  have hup := norm_wv_le α hs
  have hW1 : ‖(wv α s) ^ (-(x : ℂ))‖ ≤ σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1) := by
    have : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_wpow _ hw0]
    exact rpow_norm_le' hσ0 hσ1 hs hlow hup (-x) (|x| + 1) (by rw [abs_neg]; linarith)
  have hW2 : ‖(wv α s) ^ (-(x : ℂ) - 1)‖ ≤ σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1) := by
    have : (-(x : ℂ) - 1) = ((-x - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_wpow _ hw0]
    refine rpow_norm_le' hσ0 hσ1 hs hlow hup (-x - 1) (|x| + 1) ?_
    rw [abs_le]
    rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hE : ‖Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α))‖
      ≤ Real.exp t * Real.exp (-(t * c1) * s) := by
    rw [norm_eexp, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (mul_nonneg ht hs) (sub_nonneg.2 hc)]
  set a := Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α)) with ha
  set W1 := (wv α s) ^ (-(x : ℂ)) with hW1def
  set W2 := (wv α s) ^ (-(x : ℂ) - 1) with hW2def
  have hP : ‖a * (-(t : ℂ) * ((s : ℂ) * (Complex.I * om α))) * W1‖ = ‖a‖ * (t * s) * ‖W1‖ := by
    simp [norm_om, abs_of_nonneg ht, abs_of_nonneg hs]
  have hQ : ‖a * ((-(x : ℂ)) * W2 * (-((s : ℂ) * (Complex.I * om α))))‖
      = ‖a‖ * (|x| * s) * ‖W2‖ := by
    simp [norm_om, abs_of_nonneg hs]
    ring
  have hR : ‖a * W1 * (Complex.I * om α)‖ = ‖a‖ * ‖W1‖ := by
    simp [norm_om]
  have hmain : ‖Ed t x α s‖ ≤ ‖a‖ * (t * s) * ‖W1‖ + ‖a‖ * (|x| * s) * ‖W2‖ + ‖a‖ * ‖W1‖ := by
    unfold Ed
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ hR.le
    rw [norm_mul, norm_om, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [hP, hQ]
  have hPw : 0 ≤ σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1) :=
    mul_nonneg (Real.rpow_nonneg hσ0.le _) (Real.rpow_nonneg (by linarith) _)
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
  have hW1n : 0 ≤ ‖W1‖ := norm_nonneg _
  have hW2n : 0 ≤ ‖W2‖ := norm_nonneg _
  have hsum : ‖a‖ * (t * s) * ‖W1‖ + ‖a‖ * (|x| * s) * ‖W2‖ + ‖a‖ * ‖W1‖
      ≤ ‖a‖ * ((1 + t + |x|) * (1 + s)) * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1)) := by
    have hx0 := abs_nonneg x
    have e1 : ‖a‖ * (t * s) * ‖W1‖ ≤ ‖a‖ * (t * s) * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1)) :=
      mul_le_mul_of_nonneg_left hW1 (by positivity)
    have e2 : ‖a‖ * (|x| * s) * ‖W2‖
        ≤ ‖a‖ * (|x| * s) * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1)) :=
      mul_le_mul_of_nonneg_left hW2 (by positivity)
    have e3 : ‖a‖ * ‖W1‖ ≤ ‖a‖ * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1)) :=
      mul_le_mul_of_nonneg_left hW1 ha0
    have e4 : ‖a‖ * (t * s) * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1))
        + ‖a‖ * (|x| * s) * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1))
        + ‖a‖ * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1))
        ≤ ‖a‖ * ((1 + t + |x|) * (1 + s)) * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1)) := by
      have : 0 ≤ ‖a‖ * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1)) := mul_nonneg ha0 hPw
      nlinarith [mul_nonneg this (mul_nonneg ht hs), mul_nonneg this (mul_nonneg hx0 hs),
        mul_nonneg this hs, mul_nonneg this ht, mul_nonneg this hx0]
    linarith
  have hs1 : (1 + s) * (1 + s) ^ (|x| + 1) = (1 + s) ^ (|x| + 1 + 1) := by
    rw [Real.rpow_add_one (ne_of_gt (by linarith : (0 : ℝ) < 1 + s)) (|x| + 1)]
    ring
  calc ‖Ed t x α s‖ ≤ _ := hmain
    _ ≤ _ := hsum
    _ ≤ (Real.exp t * Real.exp (-(t * c1) * s)) * ((1 + t + |x|) * (1 + s))
          * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1)) := by
        have h0 : 0 ≤ (1 + t + |x|) * (1 + s) * (σ ^ (-(|x| + 1)) * (1 + s) ^ (|x| + 1)) :=
          mul_nonneg (by positivity) hPw
        nlinarith [mul_le_mul_of_nonneg_right hE h0]
    _ = _ := by
        rw [← hs1]
        generalize (1 + s) ^ (|x| + 1) = P
        ring

lemma integrable_Bn {t : ℝ} (ht : 0 < t) (x : ℝ) {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    IntegrableOn (fun s => Bn t x α s) (Ioi 0) := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩
  have hg := int_poly_exp |x| (t * Real.cos α) (mul_pos ht hcos)
  refine Integrable.mono' (hg.const_mul (Real.exp t * Real.sin α ^ (-|x|)))
    ((continuousOn_Bn t x α hα (by linarith [Real.pi_pos])).aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
  have := norm_Bn_le t x hsin (le_refl _) (le_refl _) (Real.sin_le_one α) (le_of_lt hs) ht.le
  calc ‖Bn t x α s‖ ≤ _ := this
    _ = _ := by ring

lemma integral_Ed_zero {t : ℝ} (ht : 0 < t) (x : ℝ) {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    ∫ s in Ioi (0 : ℝ), Ed t x α s = 0 := by
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hβ : 0 < t * Real.cos α := mul_pos ht hcos
  -- integrability of Ed
  have hEdint : IntegrableOn (fun s => Ed t x α s) (Ioi 0) := by
    have hg := (int_poly_exp (|x| + 1 + 1) (t * Real.cos α) hβ).const_mul
      (Real.exp t * Real.sin α ^ (-(|x| + 1)) * (1 + t + |x|))
    have hm : AEStronglyMeasurable (fun s => deriv (fun r => Kn t x α r) s)
        (volume.restrict (Ioi (0 : ℝ))) := (measurable_deriv _).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun s => Ed t x α s) (volume.restrict (Ioi (0 : ℝ))) := by
      refine hm.congr ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      exact (hasDerivAt_Kn t x hα (by linarith) hs).deriv
    refine Integrable.mono' hg hm2 ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
    exact norm_Ed_le t x hsin (le_refl _) (le_refl _) (Real.sin_le_one α) (le_of_lt hs) ht.le
  have hK0 : ContinuousAt (fun r : ℝ => Kn t x α r) 0 := by
    have h1 : ContinuousAt (fun r : ℝ => (wv α r) ^ (-(x : ℂ))) 0 := by
      refine ContinuousAt.cpow (by unfold wv; fun_prop) continuousAt_const ?_
      simp [wv]
    unfold Kn Fn
    fun_prop
  have hKtend : Tendsto (fun r : ℝ => Kn t x α r) atTop (𝓝 0) := by
    have hg := tendsto_poly_exp (|x| + 1) (t * Real.cos α) hβ
    have hg2 := hg.const_mul (Real.exp t * Real.sin α ^ (-|x|))
    simp only [mul_zero] at hg2
    refine squeeze_zero_norm' ?_ hg2
    filter_upwards [eventually_gt_atTop 0] with s hs
    have := norm_Bn_le t x hsin (le_refl _) (le_refl _) (Real.sin_le_one α) hs.le ht.le
    have hK : ‖Kn t x α s‖ = s * ‖Fn t x α s‖ := by
      unfold Kn
      simp [norm_om, abs_of_pos hs]
    have hB : ‖Bn t x α s‖ = ‖Fn t x α s‖ := by
      unfold Bn; rw [norm_mul, norm_om, mul_one]
    rw [hK, ← hB]
    have h1s : (1 + s) ^ (|x| + 1) = (1 + s) ^ |x| * (1 + s) := by
      rw [Real.rpow_add (by linarith : (0 : ℝ) < 1 + s), Real.rpow_one]
    have hpos : 0 ≤ Real.exp t * (Real.exp (-(t * Real.cos α) * s) * (Real.sin α ^ (-|x|) * (1 + s) ^ |x|)) :=
      by positivity
    calc s * ‖Bn t x α s‖ ≤ (1 + s) * ‖Bn t x α s‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (1 + s) * (Real.exp t * (Real.exp (-(t * Real.cos α) * s) *
            (Real.sin α ^ (-|x|) * (1 + s) ^ |x|))) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by
          rw [h1s]
          ring
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r : ℝ => Kn t x α r)
    (f' := fun s => Ed t x α s) (a := 0) (m := 0) hK0.continuousWithinAt
    (fun s hs => hasDerivAt_Kn t x hα (by linarith) hs) hEdint hKtend
  rw [this]
  simp [Kn]

lemma hasDerivAt_Aint {t : ℝ} (ht : 0 < t) (x : ℝ) {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    HasDerivAt (fun a : ℝ => ∫ s in Ioi (0 : ℝ), Bn t x a s) 0 α := by
  have hpi := Real.pi_pos
  have ha0 : 0 < α / 2 := by positivity
  have hab : α / 2 < α := by linarith
  have hbα : α < (α + Real.pi / 2) / 2 := by linarith
  have hb2 : (α + Real.pi / 2) / 2 < Real.pi / 2 := by linarith
  have hσ0 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hc1 : 0 < Real.cos ((α + Real.pi / 2) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hb2⟩
  have hmem : Ioo (α / 2) ((α + Real.pi / 2) / 2) ∈ 𝓝 α := Ioo_mem_nhds hab hbα
  have hbound_int : Integrable (fun s : ℝ =>
      (Real.exp t * Real.sin (α / 2) ^ (-(|x| + 1)) * (1 + t + |x|)) *
        (Real.exp (-(t * Real.cos ((α + Real.pi / 2) / 2)) * s) * (1 + s) ^ (|x| + 1 + 1)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (int_poly_exp _ _ (mul_pos ht hc1)).const_mul _
  have hm1 : ∀ᶠ a' in 𝓝 α, AEStronglyMeasurable (fun s => Bn t x a' s)
      (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hmem] with a' ha'
    exact (continuousOn_Bn t x a' (by linarith [ha'.1]) (by linarith [ha'.2])).aestronglyMeasurable
      measurableSet_Ioi
  have hm2 : AEStronglyMeasurable (fun s => Ed t x α s) (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : AEStronglyMeasurable (fun s => deriv (fun r => Kn t x α r) s)
        (volume.restrict (Ioi (0 : ℝ))) := (measurable_deriv _).aestronglyMeasurable
    refine hm.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    exact (hasDerivAt_Kn t x hα (by linarith) hs).deriv
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun a s => Bn t x a s)
    (F' := fun a s => Ed t x a s) (x₀ := α) hmem hm1 (integrable_Bn ht x hα hα2) hm2 ?_ hbound_int ?_
  · have h0 := integral_Ed_zero ht x hα hα2
    rw [h0] at key
    exact key.2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs a' ha' => ?_)
    have h1 : Real.sin (α / 2) ≤ Real.sin a' :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ha'.2]) ha'.1.le
    have h2 : Real.cos ((α + Real.pi / 2) / 2) ≤ Real.cos a' :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ha'.1]) (by linarith) ha'.2.le
    exact norm_Ed_le t x hσ0 h1 h2 (Real.sin_le_one a') (le_of_lt hs) ht.le
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs a' ha' => ?_)
    exact hasDerivAt_Bn t x (by linarith [ha'.1]) (by linarith [ha'.2]) hs

lemma Aint_const {t : ℝ} (ht : 0 < t) (x : ℝ) {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    ∫ s in Ioi (0 : ℝ), Bn t x α s = ∫ s in Ioi (0 : ℝ), Bn t x (Real.pi / 4) s := by
  have hpi := Real.pi_pos
  exact IsOpen.is_const_of_deriv_eq_zero (𝕜 := ℝ)
    (f := fun a : ℝ => ∫ s in Ioi (0 : ℝ), Bn t x a s) (s := Ioo 0 (Real.pi / 2))
    isOpen_Ioo isPreconnected_Ioo
    (fun a ha => (hasDerivAt_Aint ht x ha.1 ha.2).differentiableAt.differentiableWithinAt)
    (fun a ha => (hasDerivAt_Aint ht x ha.1 ha.2).deriv)
    (x := α) (y := Real.pi / 4) ⟨hα, hα2⟩ ⟨by linarith, by linarith⟩

lemma continuous_om : Continuous om := by
  unfold om
  fun_prop

lemma Bn_zero_im {t x s : ℝ} (hs1 : s ≤ 1) : (Bn t x 0 s).im = 0 := by
  have h : Bn t x 0 s = ((Real.exp (-t * (-1 + s)) * (1 - s) ^ (-x) : ℝ) : ℂ) := by
    have h1 : (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) := by push_cast; ring
    have h2 : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
    simp only [Bn, Fn, om, wv, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [h1, h2, ← Complex.ofReal_cpow (by linarith)]
    push_cast
    ring_nf
  rw [h]
  exact Complex.ofReal_im _

lemma tendsto_im_lt {t x s : ℝ} (hs1 : s < 1) :
    Tendsto (fun α : ℝ => (Bn t x α s).im) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun α : ℝ => Bn t x α s) 0 := by
    have h1 : ContinuousAt (fun α : ℝ => (wv α s) ^ (-(x : ℂ))) 0 := by
      refine ContinuousAt.cpow ?_ continuousAt_const ?_
      · unfold wv
        have := continuous_om
        fun_prop
      · left
        simp [wv, om]
        linarith
    have := continuous_om
    unfold Bn Fn
    fun_prop
  have h0 := Bn_zero_im (t := t) (x := x) hs1.le
  have h2 := (Complex.continuous_im.continuousAt.tendsto).comp hc.tendsto
  rw [h0] at h2
  exact h2.mono_left nhdsWithin_le_nhds

lemma tendsto_Bn_gt {t x s : ℝ} (hs : 1 < s) :
    Tendsto (fun α : ℝ => Bn t x α s) (𝓝[>] 0)
      (𝓝 (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ))
        + (((Real.log (s - 1) : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I) * (-(x : ℂ))))) := by
  have hcomp : Continuous (fun α : ℝ => wv α s) := by
    unfold wv
    have := continuous_om
    fun_prop
  have hwlim : Tendsto (fun α : ℝ => wv α s) (𝓝[>] 0) (𝓝[{z : ℂ | z.im < 0}] (wv 0 s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (hcomp.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by positivity)] with α hα
      show (wv α s).im < 0
      rw [wv_im]
      have := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
      nlinarith
  have hw0 : wv 0 s = ((1 - s : ℝ) : ℂ) := by
    simp [wv, om]
  have hre : (wv 0 s).re < 0 := by rw [hw0]; simp; linarith
  have him : (wv 0 s).im = 0 := by rw [hw0]; simp
  have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp hwlim
  have hn : ‖wv 0 s‖ = s - 1 := by
    rw [hw0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  rw [hn] at hlog
  have hA : Tendsto (fun α : ℝ => -(t : ℂ) * (-1 + (s : ℂ) * om α)) (𝓝[>] 0)
      (𝓝 (-(t : ℂ) * (-1 + (s : ℂ)))) := by
    have : Continuous (fun α : ℝ => -(t : ℂ) * (-1 + (s : ℂ) * om α)) := by
      have := continuous_om
      fun_prop
    have h := this.tendsto 0
    simp only [om, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hom : Tendsto om (𝓝[>] 0) (𝓝 1) := by
    have h := continuous_om.tendsto 0
    simp only [om, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsum := hA.add (hlog.mul_const (-(x : ℂ)))
  have hexp := ((Complex.continuous_exp.tendsto _).comp hsum).mul hom
  simp only [mul_one] at hexp
  refine hexp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by positivity)] with α hα
  have hwα : wv α s ≠ 0 := by
    intro h0
    have : (wv α s).im = 0 := by rw [h0]; simp
    rw [wv_im] at this
    have := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    nlinarith
  unfold Bn Fn
  simp only [Function.comp]
  rw [Complex.cpow_def_of_ne_zero hwα, Complex.exp_add]

lemma integrable_bound_lim {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    IntegrableOn (fun s : ℝ => Real.exp (-(t / 2) * s) * |s - 1| ^ (-x)) (Ioi 0) := by
  have hr : (-1 : ℝ) < -x := by linarith
  have h01 : IntegrableOn (fun s : ℝ => |s - 1| ^ (-x)) (Ioc 0 1) := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).comp_sub_left 1
    have h2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-x)) volume 0 1 := by
      simpa using h1.symm
    have h3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 h2
    refine h3.congr_fun (fun s hs => ?_) measurableSet_Ioc
    show (1 - s) ^ (-x) = |s - 1| ^ (-x)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
  have h12 : IntegrableOn (fun s : ℝ => |s - 1| ^ (-x)) (Ioc 1 2) := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).comp_sub_right 1
    have h2 : IntervalIntegrable (fun s : ℝ => (s - 1) ^ (-x)) volume 1 2 := by
      simpa [one_add_one_eq_two] using h1
    have h3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 h2
    refine h3.congr_fun (fun s hs => ?_) measurableSet_Ioc
    show (s - 1) ^ (-x) = |s - 1| ^ (-x)
    rw [abs_of_nonneg (by linarith [hs.1])]
  have h02 : IntegrableOn (fun s : ℝ => |s - 1| ^ (-x)) (Ioc 0 2) := by
    have := h01.union h12
    rwa [Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)] at this
  have hmeas : AEStronglyMeasurable (fun s : ℝ => Real.exp (-(t / 2) * s) * |s - 1| ^ (-x))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  have hA : IntegrableOn (fun s : ℝ => Real.exp (-(t / 2) * s) * |s - 1| ^ (-x)) (Ioc 0 2) := by
    refine Integrable.mono' h02 (hmeas.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioi_self.trans (subset_refl _)) le_rfl)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : Real.exp (-(t / 2) * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hs.1]
    have h0 : 0 ≤ |s - 1| ^ (-x) := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith
  have hB : IntegrableOn (fun s : ℝ => Real.exp (-(t / 2) * s) * |s - 1| ^ (-x)) (Ioi 2) := by
    have h1 := int_poly_exp 0 (t / 2) (by linarith)
    simp only [Real.rpow_zero, mul_one] at h1
    refine Integrable.mono' (h1.mono_set (Ioi_subset_Ioi (by norm_num)))
      (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num)) le_rfl)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : (1 : ℝ) ≤ |s - 1| := by
      rw [abs_of_nonneg (by linarith [hs.out])]
      linarith [hs.out]
    have : |s - 1| ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by linarith)
    have h3 : 0 ≤ Real.exp (-(t / 2) * s) := (Real.exp_pos _).le
    nlinarith
  have := hA.union hB
  rwa [Ioc_union_Ioi_eq_Ioi (by norm_num)] at this

lemma norm_Bn_le_lim {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : 0 ≤ x) {α s : ℝ} (hα0 : 0 < α)
    (hα : α ≤ Real.pi / 3) (hs : 0 < s) (hs1 : s ≠ 1) :
    ‖Bn t x α s‖ ≤ Real.exp t * (Real.exp (-(t / 2) * s) * |s - 1| ^ (-x)) := by
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcos : (1 : ℝ) / 2 ≤ Real.cos α := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (by linarith) hα
  have hw1 : |s - 1| ≤ ‖wv α s‖ := abs_sub_le_norm_wv hs.le (Real.cos_le_one α)
  have habs : 0 < |s - 1| := abs_pos.2 (sub_ne_zero.2 hs1)
  have hw0 : wv α s ≠ 0 := wv_ne_zero hsin s
  unfold Bn
  rw [norm_mul, norm_om, mul_one, norm_Fn t x α s hw0]
  have h1 : ‖wv α s‖ ^ (-x) ≤ |s - 1| ^ (-x) :=
    Real.rpow_le_rpow_of_nonpos habs hw1 (by linarith)
  have h2 : Real.exp (t - t * s * Real.cos α) ≤ Real.exp t * Real.exp (-(t / 2) * s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (mul_nonneg ht.le hs.le) (sub_nonneg.2 hcos)]
  calc Real.exp (t - t * s * Real.cos α) * ‖wv α s‖ ^ (-x)
      ≤ (Real.exp t * Real.exp (-(t / 2) * s)) * |s - 1| ^ (-x) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    _ = _ := by ring

lemma gamma_int {t : ℝ} (ht : 0 < t) {x : ℝ} (hx1 : x < 1) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (-x) = (1 / t) ^ (1 - x) * Real.Gamma (1 - x) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - x) (r := t) (by linarith) ht
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  show Real.exp (-(t * u)) * u ^ (-x) = u ^ (1 - x - 1) * Real.exp (-(t * u))
  rw [show 1 - x - 1 = -x by ring, mul_comm]

lemma tendsto_J0 {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun α : ℝ => ∫ s in Ioi (0 : ℝ), (Bn t x α s).im) (𝓝[>] 0)
      (𝓝 (Real.sin (Real.pi * x) * ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (-x))) := by
  have hpi := Real.pi_pos
  let L : ℝ → ℝ := (Ioi (1 : ℝ)).indicator
    (fun s => Real.sin (Real.pi * x) * (Real.exp (-(t * (s - 1))) * (s - 1) ^ (-x)))
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := 𝓝[>] (0 : ℝ))
    (F := fun α s => (Bn t x α s).im) (f := L)
    (fun s => Real.exp t * (Real.exp (-(t / 2) * s) * |s - 1| ^ (-x))) ?_ ?_
    ((integrable_bound_lim ht hx0.le hx1).const_mul (Real.exp t)) ?_
  · have hI : ∫ s in Ioi (0 : ℝ), L s
        = Real.sin (Real.pi * x) * ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (-x) := by
      show ∫ s in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator _ s = _
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, integral_const_mul]
      congr 1
      have hmp := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).setIntegral_preimage_emb
        (measurableEmbedding_addRight (1 : ℝ))
        (fun y => Real.exp (-(t * (y - 1))) * (y - 1) ^ (-x)) (Ioi 1)
      have hpre : (fun y : ℝ => y + 1) ⁻¹' Ioi 1 = Ioi 0 := by
        ext y; simp
      rw [hpre] at hmp
      simp only [add_sub_cancel_right] at hmp
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      exact hmp.symm
    rw [hI] at hlim
    exact hlim
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 3 by positivity)] with α hα
    have hc := continuousOn_Bn t x α hα.1 (by linarith [hα.2, Real.pi_pos])
    exact (Complex.continuous_im.comp_continuousOn hc).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 3 by positivity)] with α hα
    have hne : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ 1 := by
      have : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by
        have := (Set.countable_singleton (1 : ℝ)).ae_notMem (volume : Measure ℝ)
        simpa using this
      exact ae_restrict_of_ae this
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with s hs hs1
    calc ‖(Bn t x α s).im‖ ≤ ‖Bn t x α s‖ := Complex.abs_im_le_norm _
      _ ≤ _ := norm_Bn_le_lim ht hx0.le hα.1 hα.2.le hs hs1
  · have hne : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ 1 := by
      have : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by
        have := (Set.countable_singleton (1 : ℝ)).ae_notMem (volume : Measure ℝ)
        simpa using this
      exact ae_restrict_of_ae this
    filter_upwards [hne] with s hs1
    rcases lt_or_gt_of_ne hs1 with h | h
    · have : L s = 0 := by
        simp only [L]
        exact Set.indicator_of_notMem (by simp; linarith) _
      rw [this]
      exact tendsto_im_lt h
    · have hz := (Complex.continuous_im.tendsto _).comp (tendsto_Bn_gt (t := t) (x := x) h)
      have : L s = Real.sin (Real.pi * x) * (Real.exp (-(t * (s - 1))) * (s - 1) ^ (-x)) := by
        simp only [L]
        exact Set.indicator_of_mem (by simpa using h) _
      have hval : (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ))
          + (((Real.log (s - 1) : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I) * (-(x : ℂ)))).im
          = Real.sin (Real.pi * x) * (Real.exp (-(t * (s - 1))) * (s - 1) ^ (-x)) := by
        rw [Complex.exp_im]
        simp
        have e1 : -(t * (-1 + s)) = -(t * (s - 1)) := by ring
        have e2 : -(Real.log (s - 1) * x) = Real.log (s - 1) * (-x) := by ring
        rw [e1, e2, Real.exp_add, Real.rpow_def_of_pos (by linarith : 0 < s - 1)]
        ring
      rw [this, ← hval]
      exact hz

noncomputable def Gn (t x : ℝ) : ℂ := ∫ s in Ioi (0 : ℝ), Bn t x (Real.pi / 4) s

lemma Gn_im {t : ℝ} (ht : 0 < t) (x : ℝ) {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    (Gn t x).im = ∫ s in Ioi (0 : ℝ), (Bn t x α s).im := by
  have hpi := Real.pi_pos
  unfold Gn
  rw [← Aint_const ht x hα hα2]
  have := ContinuousLinearMap.integral_comp_comm Complex.imCLM (integrable_Bn ht x hα hα2)
  simpa using this.symm

lemma Gn_im_base {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (Gn t x).im = Real.sin (Real.pi * x) * ((1 / t) ^ (1 - x) * Real.Gamma (1 - x)) := by
  have hpi := Real.pi_pos
  have h1 := tendsto_J0 ht hx0 hx1
  have h2 : Tendsto (fun α : ℝ => ∫ s in Ioi (0 : ℝ), (Bn t x α s).im) (𝓝[>] 0)
      (𝓝 (Gn t x).im) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 3 by positivity)] with α hα
    exact Gn_im ht x hα.1 (by linarith [hα.2])
  rw [gamma_int ht hx1] at h1
  exact tendsto_nhds_unique h2 h1

lemma hasDerivAt_Fn (t x : ℝ) {α s : ℝ} (hα : 0 < α) (hα2 : α < Real.pi) (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => Fn t x α r)
      (om α * (-(t : ℂ) * Fn t x α s + (x : ℂ) * Fn t (x + 1) α s)) s := by
  have hmu : HasDerivAt (fun r : ℝ => (-1 : ℂ) + (r : ℂ) * om α) (om α) s := by
    have := ((hasDerivAt_id s).ofReal_comp.mul_const (om α)).const_add (-1 : ℂ)
    simpa using this
  have he : HasDerivAt (fun r : ℝ => Complex.exp (-(t : ℂ) * (-1 + (r : ℂ) * om α)))
      (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α)) * (-(t : ℂ) * om α)) s :=
    (hmu.const_mul (-(t : ℂ))).cexp
  have hw : HasDerivAt (fun r : ℝ => wv α r) (-(om α)) s := by
    have := ((hasDerivAt_id s).ofReal_comp.mul_const (om α)).const_sub (1 : ℂ)
    simpa [wv] using this
  have hp : HasDerivAt (fun r : ℝ => (wv α r) ^ (-(x : ℂ)))
      ((-(x : ℂ)) * (wv α s) ^ (-(x : ℂ) - 1) * (-(om α))) s :=
    (Complex.hasStrictDerivAt_cpow_const (c := -(x : ℂ)) (wv_slit hα hα2 hs)).hasDerivAt.comp s hw
  have := he.mul hp
  have h2 := this.congr_deriv (g' := om α * (-(t : ℂ) * Fn t x α s + (x : ℂ) * Fn t (x + 1) α s)) (by
    unfold Fn
    have : (-(((x + 1 : ℝ)) : ℂ)) = -(x : ℂ) - 1 := by push_cast; ring
    rw [this]
    ring)
  exact h2

lemma Fn_zero (t x α : ℝ) : Fn t x α 0 = (Real.exp t : ℂ) := by
  simp [Fn, wv]

lemma tendsto_Fn {t : ℝ} (ht : 0 < t) (x : ℝ) {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    Tendsto (fun r : ℝ => Fn t x α r) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hg := tendsto_poly_exp |x| (t * Real.cos α) (mul_pos ht hcos)
  have hg2 := hg.const_mul (Real.exp t * Real.sin α ^ (-|x|))
  simp only [mul_zero] at hg2
  refine squeeze_zero_norm' ?_ hg2
  filter_upwards [eventually_gt_atTop 0] with s hs
  have := norm_Bn_le t x hsin (le_refl _) (le_refl _) (Real.sin_le_one α) hs.le ht.le
  have hB : ‖Bn t x α s‖ = ‖Fn t x α s‖ := by
    unfold Bn; rw [norm_mul, norm_om, mul_one]
  rw [← hB]
  calc ‖Bn t x α s‖ ≤ _ := this
    _ = _ := by ring

lemma Gn_rec {t : ℝ} (ht : 0 < t) (x : ℝ) :
    -(t : ℂ) * Gn t x + (x : ℂ) * Gn t (x + 1) = -(Real.exp t : ℂ) := by
  have hpi := Real.pi_pos
  have hα : 0 < Real.pi / 4 := by positivity
  have hα2 : Real.pi / 4 < Real.pi / 2 := by linarith
  have hα3 : Real.pi / 4 < Real.pi := by linarith
  have hint : IntegrableOn (fun s => om (Real.pi / 4) *
      (-(t : ℂ) * Fn t x (Real.pi / 4) s + (x : ℂ) * Fn t (x + 1) (Real.pi / 4) s)) (Ioi 0) := by
    have h1 := (integrable_Bn ht x hα hα2).const_mul (-(t : ℂ))
    have h2 := (integrable_Bn ht (x + 1) hα hα2).const_mul (x : ℂ)
    refine IntegrableOn.congr_fun (h1.add h2) (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Bn]
    ring
  have hK0 : ContinuousAt (fun r : ℝ => Fn t x (Real.pi / 4) r) 0 := by
    have h1 : ContinuousAt (fun r : ℝ => (wv (Real.pi / 4) r) ^ (-(x : ℂ))) 0 := by
      refine ContinuousAt.cpow (by unfold wv; fun_prop) continuousAt_const ?_
      simp [wv]
    unfold Fn
    fun_prop
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r : ℝ => Fn t x (Real.pi / 4) r)
    (f' := fun s => om (Real.pi / 4) *
      (-(t : ℂ) * Fn t x (Real.pi / 4) s + (x : ℂ) * Fn t (x + 1) (Real.pi / 4) s))
    (a := 0) (m := 0) hK0.continuousWithinAt
    (fun s hs => hasDerivAt_Fn t x hα hα3 hs) hint (tendsto_Fn ht x hα hα2)
  rw [Fn_zero] at key
  have h1 := (integrable_Bn ht x hα hα2).const_mul (-(t : ℂ))
  have h2 := (integrable_Bn ht (x + 1) hα hα2).const_mul (x : ℂ)
  have hsplit : ∫ s in Ioi (0 : ℝ), om (Real.pi / 4) *
      (-(t : ℂ) * Fn t x (Real.pi / 4) s + (x : ℂ) * Fn t (x + 1) (Real.pi / 4) s)
      = -(t : ℂ) * Gn t x + (x : ℂ) * Gn t (x + 1) := by
    unfold Gn
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [Bn]
    ring
  rw [← hsplit, key]
  ring

noncomputable def Psi (t x : ℝ) : ℝ := Real.pi * t ^ (x - 1) / Real.Gamma x

lemma Psi_succ {t : ℝ} (ht : 0 < t) {z : ℝ} (hz : 0 < z) :
    Psi t (z + 1) = t * Psi t z / z := by
  unfold Psi
  have e1 : t ^ (z + 1 - 1) = t ^ z := by ring_nf
  have e2 : t ^ z = t ^ (z - 1) * t := by
    rw [← Real.rpow_add_one ht.ne' (z - 1)]
    ring_nf
  have hg : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hz
  rw [Real.Gamma_add_one hz.ne', e1, e2]
  field_simp

lemma Gn_im_rec {t : ℝ} (ht : 0 < t) (x : ℝ) :
    -t * (Gn t x).im + x * (Gn t (x + 1)).im = 0 := by
  have := congrArg Complex.im (Gn_rec ht x)
  simpa using this

lemma Gn_im_eq_Psi {t : ℝ} (ht : 0 < t) :
    ∀ n : ℕ, ∀ y : ℝ, 0 < y → y < 1 → (Gn t (y + n)).im = Psi t (y + n) := by
  intro n
  induction n with
  | zero =>
    intro y hy0 hy1
    simp only [Nat.cast_zero, add_zero]
    rw [Gn_im_base ht hy0 hy1]
    unfold Psi
    have hs : 0 < Real.sin (Real.pi * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hg : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy0
    have hrefl := Real.Gamma_mul_Gamma_one_sub y
    have hpow : (1 / t) ^ (1 - y) = t ^ (y - 1) := by
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
      congr 1
      ring
    rw [hpow]
    field_simp
    rw [eq_div_iff hs.ne'] at hrefl
    nlinarith [hrefl]
  | succ n ih =>
    intro y hy0 hy1
    have hpos : 0 < y + n := by positivity
    have h1 := Gn_im_rec ht (y + n)
    have h2 := ih y hy0 hy1
    have e : y + ((n + 1 : ℕ) : ℝ) = y + n + 1 := by push_cast; ring
    rw [e, Psi_succ ht hpos, ← h2]
    rw [eq_div_iff hpos.ne']
    linarith

noncomputable def Dx (t x α s : ℝ) : ℂ := -Complex.log (wv α s) * Bn t x α s

lemma hasDerivAt_Bn_x (t x : ℝ) {α s : ℝ} (hα : 0 < α) (hα2 : α < Real.pi) (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => Bn t y α s) (Dx t x α s) x := by
  have hw0 : wv α s ≠ 0 := slitPlane_ne_zero (wv_slit hα hα2 hs)
  have hg : HasDerivAt (fun y : ℝ => -(y : ℂ)) (-1) x := by
    exact (hasDerivAt_id' x).ofReal_comp.neg
  have hc : HasDerivAt (fun y : ℝ => (wv α s) ^ (-(y : ℂ)))
      ((wv α s) ^ (-(x : ℂ)) * Complex.log (wv α s) * (-1)) x :=
    (Complex.hasStrictDerivAt_const_cpow (y := -(x : ℂ)) (Or.inl hw0)).hasDerivAt.comp x hg
  have := (hc.const_mul (Complex.exp (-(t : ℂ) * (-1 + (s : ℂ) * om α)))).mul_const (om α)
  have h2 := this.congr_deriv (g' := Dx t x α s) (by unfold Dx Bn Fn; ring)
  exact h2

lemma norm_log_le {w : ℂ} {σ : ℝ} (hσ : 0 < σ) (h1 : σ ≤ ‖w‖) :
    ‖Complex.log w‖ ≤ ‖w‖ + 1 / σ + Real.pi := by
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hσ h1
  have hlog : |Real.log ‖w‖| ≤ ‖w‖ + 1 / σ := by
    rcases le_or_gt 1 ‖w‖ with h | h
    · rw [abs_of_nonneg (Real.log_nonneg h)]
      have := Real.log_le_sub_one_of_pos hw0
      have : 0 ≤ 1 / σ := by positivity
      linarith
    · rw [abs_of_neg (Real.log_neg hw0 h)]
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hw0)
      rw [Real.log_inv] at h2
      have h3 : ‖w‖⁻¹ ≤ 1 / σ := by
        rw [one_div]
        exact inv_anti₀ hσ h1
      linarith
  calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (‖w‖ + 1 / σ) + Real.pi := by
        rw [Complex.log_re, Complex.log_im]
        exact add_le_add hlog (Complex.abs_arg_le_pi w)

lemma norm_Bn_le_N (t x N : ℝ) {α σ c1 : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ Real.sin α)
    (hc : c1 ≤ Real.cos α) (hsin1 : Real.sin α ≤ 1) {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hxN : |x| ≤ N) :
    ‖Bn t x α s‖ ≤ Real.exp t * (Real.exp (-(t * c1) * s) * (σ ^ (-N) * (1 + s) ^ N)) := by
  have hw0 : wv α s ≠ 0 := wv_ne_zero (lt_of_lt_of_le hσ0 hσ) s
  unfold Bn
  rw [norm_mul, norm_om, mul_one, norm_Fn t x α s hw0]
  have h1 : ‖wv α s‖ ^ (-x) ≤ σ ^ (-N) * (1 + s) ^ N := by
    refine rpow_norm_le' hσ0 (hσ.trans hsin1) hs (hσ.trans (sin_le_norm_wv (hσ0.le.trans hσ) s))
      (norm_wv_le α hs) (-x) N (by rw [abs_neg]; exact hxN)
  have h2 : Real.exp (t - t * s * Real.cos α) ≤ Real.exp t * Real.exp (-(t * c1) * s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (mul_nonneg ht hs) (sub_nonneg.2 hc)]
  have hN0 : 0 ≤ σ ^ (-N) * (1 + s) ^ N :=
    mul_nonneg (Real.rpow_nonneg hσ0.le _) (Real.rpow_nonneg (by linarith) _)
  calc Real.exp (t - t * s * Real.cos α) * ‖wv α s‖ ^ (-x)
      ≤ (Real.exp t * Real.exp (-(t * c1) * s)) * (σ ^ (-N) * (1 + s) ^ N) :=
        mul_le_mul h2 h1 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    _ = _ := by ring

lemma norm_Dx_le (t x N : ℝ) {α σ c1 : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ Real.sin α)
    (hc : c1 ≤ Real.cos α) (hsin1 : Real.sin α ≤ 1) {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hxN : |x| ≤ N) :
    ‖Dx t x α s‖ ≤ ((1 + 1 / σ + Real.pi) * Real.exp t * σ ^ (-N)) *
      (Real.exp (-(t * c1) * s) * (1 + s) ^ (N + 1)) := by
  have hpi := Real.pi_pos
  have hlow : σ ≤ ‖wv α s‖ := hσ.trans (sin_le_norm_wv (hσ0.le.trans hσ) s)
  have hup := norm_wv_le α hs
  have hlog := norm_log_le hσ0 hlow
  have hB := norm_Bn_le_N t x N hσ0 hσ hc hsin1 hs ht hxN
  have hK : ‖Complex.log (wv α s)‖ ≤ (1 + 1 / σ + Real.pi) * (1 + s) := by
    have : 0 ≤ 1 / σ := by positivity
    nlinarith
  have hs1 : (1 + s) * (1 + s) ^ N = (1 + s) ^ (N + 1) := by
    rw [Real.rpow_add_one (ne_of_gt (by linarith : (0 : ℝ) < 1 + s)) N]
    ring
  unfold Dx
  rw [norm_mul, norm_neg]
  have hBn : 0 ≤ ‖Bn t x α s‖ := norm_nonneg _
  have hpos : 0 ≤ Real.exp t * (Real.exp (-(t * c1) * s) * (σ ^ (-N) * (1 + s) ^ N)) := by
    positivity
  calc ‖Complex.log (wv α s)‖ * ‖Bn t x α s‖
      ≤ ((1 + 1 / σ + Real.pi) * (1 + s)) *
        (Real.exp t * (Real.exp (-(t * c1) * s) * (σ ^ (-N) * (1 + s) ^ N))) :=
        mul_le_mul hK hB hBn (by positivity)
    _ = _ := by
        rw [← hs1]
        generalize (1 + s) ^ N = P
        ring

lemma continuousOn_Dx (t x α : ℝ) (hα : 0 < α) (hα2 : α < Real.pi) :
    ContinuousOn (fun s : ℝ => Dx t x α s) (Ioi 0) := by
  have h1 : ContinuousOn (fun s : ℝ => Complex.log (wv α s)) (Ioi 0) := by
    refine ContinuousOn.clog ?_ (fun s hs => wv_slit hα hα2 hs)
    unfold wv
    have := continuous_om
    fun_prop
  have h2 := continuousOn_Bn t x α hα hα2
  unfold Dx
  exact h1.neg.mul h2

lemma abs_le_of_mem (x₀ y : ℝ) (hy : y ∈ Ioo (x₀ - 1) (x₀ + 1)) : |y| ≤ |x₀| + 1 := by
  rw [abs_le]
  rcases abs_cases x₀ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> constructor <;> linarith [hy.1, hy.2]

lemma hasDerivAt_Gn_x {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    HasDerivAt (Gn t) (∫ s in Ioi (0 : ℝ), Dx t x₀ (Real.pi / 4) s) x₀ := by
  have hpi := Real.pi_pos
  have hα : 0 < Real.pi / 4 := by positivity
  have hα2 : Real.pi / 4 < Real.pi / 2 := by linarith
  have hα3 : Real.pi / 4 < Real.pi := by linarith
  have hsin : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_pos_of_lt_pi hα hα3
  have hcos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hmem : Ioo (x₀ - 1) (x₀ + 1) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hbound_int : Integrable (fun s : ℝ =>
      ((1 + 1 / Real.sin (Real.pi / 4) + Real.pi) * Real.exp t * Real.sin (Real.pi / 4) ^ (-(|x₀| + 1))) *
        (Real.exp (-(t * Real.cos (Real.pi / 4)) * s) * (1 + s) ^ (|x₀| + 1 + 1)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (int_poly_exp _ _ (mul_pos ht hcos)).const_mul _
  have hm1 : ∀ᶠ y in 𝓝 x₀, AEStronglyMeasurable (fun s => Bn t y (Real.pi / 4) s)
      (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall (fun y =>
      (continuousOn_Bn t y _ hα hα3).aestronglyMeasurable measurableSet_Ioi)
  have hm2 : AEStronglyMeasurable (fun s => Dx t x₀ (Real.pi / 4) s)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (continuousOn_Dx t x₀ _ hα hα3).aestronglyMeasurable measurableSet_Ioi
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun y s => Bn t y (Real.pi / 4) s)
    (F' := fun y s => Dx t y (Real.pi / 4) s) (x₀ := x₀) hmem hm1
    (integrable_Bn ht x₀ hα hα2) hm2 ?_ hbound_int ?_
  · exact key.2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs y hy => ?_)
    exact norm_Dx_le t y (|x₀| + 1) hsin le_rfl le_rfl (Real.sin_le_one _) (le_of_lt hs) ht.le
      (abs_le_of_mem x₀ y hy)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs y hy => ?_)
    exact hasDerivAt_Bn_x t y hα hα3 hs

noncomputable def PsiD (t : ℝ) (k : ℕ) : ℝ :=
  Real.pi * t ^ k * (Real.log t - (-Real.eulerMascheroniConstant + (harmonic k : ℝ)))
    / (k.factorial : ℝ)

lemma hasDerivAt_Psi {t : ℝ} (ht : 0 < t) (k : ℕ) :
    HasDerivAt (Psi t) (PsiD t k) ((k : ℝ) + 1) := by
  have hΓ := Real.hasDerivAt_Gamma_nat k
  have hΓ0 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have ht' : HasDerivAt (fun x : ℝ => t ^ (x - 1))
      (Real.log t * 1 * t ^ ((k : ℝ) + 1 - 1)) ((k : ℝ) + 1) :=
    HasDerivAt.const_rpow ht ((hasDerivAt_id' ((k : ℝ) + 1)).sub_const 1)
  have h := (ht'.const_mul Real.pi).div hΓ hΓ0
  have hk : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 := h.congr_deriv (g' := PsiD t k) (by
    rw [hk]
    unfold PsiD
    rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast]
    field_simp)
  exact h2

lemma Gn_deriv_im {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (∫ s in Ioi (0 : ℝ), Dx t ((k : ℝ) + 1) (Real.pi / 4) s).im = PsiD t k := by
  have hG := hasDerivAt_Gn_x ht ((k : ℝ) + 1)
  have hJ : HasDerivAt (fun x => (Gn t x).im)
      ((∫ s in Ioi (0 : ℝ), Dx t ((k : ℝ) + 1) (Real.pi / 4) s).im) ((k : ℝ) + 1) := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt ((k : ℝ) + 1) hG
    exact this
  have hΨ := hasDerivAt_Psi ht k
  have hpunct : ∀ᶠ x in 𝓝[≠] ((k : ℝ) + 1), (Gn t x).im = Psi t x := by
    have hmem : Ioo ((k : ℝ)) ((k : ℝ) + 2) ∈ 𝓝 ((k : ℝ) + 1) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx hx1
    have hx1' : x ≠ (k : ℝ) + 1 := hx1
    rcases lt_or_gt_of_ne hx1' with h | h
    · have := Gn_im_eq_Psi ht k (x - k) (by linarith [hx.1]) (by linarith)
      simpa using this
    · have := Gn_im_eq_Psi ht (k + 1) (x - (k + 1)) (by linarith) (by linarith [hx.2])
      simpa using this
  have hJcont := hJ.continuousAt
  have hΨcont := hΨ.continuousAt
  have hl1 : Tendsto (fun x => (Gn t x).im) (𝓝[≠] ((k : ℝ) + 1)) (𝓝 ((Gn t ((k : ℝ) + 1)).im)) :=
    hJcont.tendsto.mono_left nhdsWithin_le_nhds
  have hl2 : Tendsto (fun x => (Gn t x).im) (𝓝[≠] ((k : ℝ) + 1)) (𝓝 (Psi t ((k : ℝ) + 1))) :=
    (hΨcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hpunct.mono (fun x hx => hx.symm))
  have hval : (Gn t ((k : ℝ) + 1)).im = Psi t ((k : ℝ) + 1) := tendsto_nhds_unique hl1 hl2
  have hev : ∀ᶠ x in 𝓝 ((k : ℝ) + 1), Psi t x = (Gn t x).im := by
    have := eventually_nhdsWithin_iff.1 hpunct
    filter_upwards [this] with x hx
    by_cases hxe : x = (k : ℝ) + 1
    · rw [hxe, hval]
    · exact (hx hxe).symm
  have hΨ2 := hJ.congr_of_eventuallyEq hev
  exact hΨ2.unique hΨ

lemma dirUp_eq : dirUp = om (Real.pi / 4) := by
  unfold dirUp om
  congr 1
  push_cast
  ring

lemma dirDown_eq : dirDown = (starRingEnd ℂ) dirUp := by
  unfold dirDown dirUp
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma log_sqrt {w : ℂ} (hw : w ≠ 0) : Complex.log (w ^ (1 / 2 : ℂ)) = (1 / 2 : ℂ) * Complex.log w := by
  rw [Complex.cpow_def_of_ne_zero hw]
  have h1 : -Real.pi < (Complex.log w * (1 / 2 : ℂ)).im := by
    have := Complex.neg_pi_lt_arg w
    have hpi := Real.pi_pos
    simp [Complex.log_im]
    linarith
  have h2 : (Complex.log w * (1 / 2 : ℂ)).im ≤ Real.pi := by
    have := Complex.arg_le_pi w
    have hpi := Real.pi_pos
    simp [Complex.log_im]
    linarith
  rw [Complex.log_exp h1 h2]
  ring

lemma integrand_eq {t : ℝ} {m : ℕ} {s : ℝ} (hs : 0 < s) :
    integrand t m (-1 + (s : ℂ) * dirUp) * dirUp
      = -(1 / 2 : ℂ) * Dx t (m : ℝ) (Real.pi / 4) s := by
  have hα : 0 < Real.pi / 4 := by positivity
  have hα3 : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hw0 : wv (Real.pi / 4) s ≠ 0 := slitPlane_ne_zero (wv_slit hα hα3 hs)
  have hneg : -(-1 + (s : ℂ) * dirUp) = wv (Real.pi / 4) s := by
    rw [dirUp_eq]; unfold wv; ring
  unfold integrand
  rw [hneg, log_sqrt hw0, dirUp_eq]
  unfold Dx Bn Fn
  have : (-(((m : ℝ)) : ℂ)) = -(m : ℂ) := by push_cast; ring
  rw [this, Complex.cpow_neg, Complex.cpow_natCast]
  ring

lemma integrand_conj {t : ℝ} {m : ℕ} {μ : ℂ} (him : μ.im ≠ 0) :
    integrand t m ((starRingEnd ℂ) μ) = (starRingEnd ℂ) (integrand t m μ) := by
  have hslit : -μ ∈ slitPlane := Or.inr (by simpa using him)
  have harg : (-μ).arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.1 hslit).1
  have hw0 : -μ ≠ 0 := (Complex.mem_slitPlane_iff_arg.1 hslit).2
  have e1 : -(starRingEnd ℂ) μ = (starRingEnd ℂ) (-μ) := (map_neg _ _).symm
  have hw1 : (starRingEnd ℂ) (-μ) ≠ 0 := (map_ne_zero _).2 hw0
  have hexp : Complex.exp (-(t : ℂ) * (starRingEnd ℂ) μ)
      = (starRingEnd ℂ) (Complex.exp (-(t : ℂ) * μ)) := by
    rw [← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  unfold integrand
  rw [e1, log_sqrt hw1, log_sqrt hw0, Complex.log_conj _ harg, hexp]
  simp only [map_mul, map_inv₀, map_pow, map_neg, map_div₀, map_one, map_ofNat]

theorem OMA.solution : type_of% @OMA.S_mo_232186.main := by
  intro m hm t ht
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpi := Real.pi_pos
  have hconj : ∀ s ∈ Ioi (0 : ℝ), integrand t (k + 1) (-1 + (s : ℂ) * dirDown) * dirDown
      = (starRingEnd ℂ) (integrand t (k + 1) (-1 + (s : ℂ) * dirUp) * dirUp) := by
    intro s hs
    have him : (-1 + (s : ℂ) * dirUp).im ≠ 0 := by
      rw [dirUp_eq]
      have h1 : (-1 + (s : ℂ) * om (Real.pi / 4)).im = s * Real.sin (Real.pi / 4) := by
        simp [om_im]
      rw [h1]
      exact (mul_pos (mem_Ioi.1 hs)
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))).ne'
    have e : -1 + (s : ℂ) * dirDown = (starRingEnd ℂ) (-1 + (s : ℂ) * dirUp) := by
      rw [dirDown_eq]
      simp
    rw [e, map_mul, ← dirDown_eq, integrand_conj him]
  rw [setIntegral_congr_fun measurableSet_Ioi hconj, integral_conj]
  have hmain : ∫ s in Ioi (0 : ℝ), integrand t (k + 1) (-1 + (s : ℂ) * dirUp) * dirUp
      = -(1 / 2 : ℂ) * ∫ s in Ioi (0 : ℝ), Dx t ((k : ℝ) + 1) (Real.pi / 4) s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have := integrand_eq (t := t) (m := k + 1) hs
    push_cast at this
    exact this
  rw [hmain]
  set D := ∫ s in Ioi (0 : ℝ), Dx t ((k : ℝ) + 1) (Real.pi / 4) s with hD
  have hDim := Gn_deriv_im ht k
  rw [← hD] at hDim
  have him : (-(1 / 2 : ℂ) * D).im = -(1 / 2) * D.im := by
    simp [Complex.mul_im]
  rw [Complex.sub_conj, him, hDim]
  simp only [Nat.add_sub_cancel]
  unfold PsiD
  push_cast
  field_simp
  ring


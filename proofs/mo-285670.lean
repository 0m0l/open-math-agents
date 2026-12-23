import OMAStatements.S_mo_285670

open Set MeasureTheory Filter Topology intervalIntegral OMA.S_mo_285670

namespace OMA.MellinCutoff

lemma quotient_pos {T σ q : ℝ} (hq : q ∈ quotientValues T σ) : 0 < q := by
  obtain ⟨d, g, e, ⟨hd, _, hc, _, _, hs⟩, _, he, rfl⟩ := hq
  have h1 : g 1 = 1 / 2 := by
    have hh := hs 0 ⟨le_rfl, hd.le⟩
    norm_num at hh
    linarith
  apply div_pos _ (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm he)))
  apply intervalIntegral.integral_pos (by linarith)
  · exact (hc.mono (fun x hx => zero_le_one.trans hx.1)).abs.pow 2
  · intro x hx
    positivity
  · exact ⟨1, ⟨le_rfl, by linarith⟩, by rw [h1]; norm_num⟩

noncomputable def hinge (b x : ℝ) := max (b - x) 0
noncomputable def ramp (d x : ℝ) := (hinge (1+d) x - hinge (1-d) x) / (2*d)
noncomputable def cut (d x : ℝ) := 4 * ramp (d/2) x - 3 * ramp d x

lemma ramp_cont (d : ℝ) : Continuous (ramp d) := by
  unfold ramp hinge
  fun_prop

lemma ramp_left {d x : ℝ} (hd : 0 < d) (hx : x ≤ 1-d) : ramp d x = 1 := by
  unfold ramp hinge
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  apply (div_eq_iff (by positivity)).2
  ring

lemma ramp_right {d x : ℝ} (hd : 0 < d) (hx : 1+d ≤ x) : ramp d x = 0 := by
  unfold ramp hinge
  rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, zero_div]

lemma ramp_mid {d x : ℝ} (ha : 1-d ≤ x) (hb : x ≤ 1+d) :
    ramp d x = (1+d-x) / (2*d) := by
  unfold ramp hinge
  rw [max_eq_left (sub_nonneg.mpr hb), max_eq_right (sub_nonpos.mpr ha), sub_zero]

lemma ramp_symm {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    ramp d (1-t) = 1 - ramp d (1+t) := by
  by_cases h : t ≤ d
  · rw [ramp_mid (by linarith) (by linarith), ramp_mid (by linarith) (by linarith)]
    field_simp
    ring
  · rw [ramp_left hd (by linarith), ramp_right hd (by linarith), sub_zero]

lemma ramp_range {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ ramp d x ∧ ramp d x ≤ 1 := by
  by_cases ha : x ≤ 1-d
  · rw [ramp_left hd ha]; norm_num
  by_cases hb : 1+d ≤ x
  · rw [ramp_right hd hb]; norm_num
  rw [ramp_mid (by linarith) (by linarith)]
  exact ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).2 (by linarith)⟩

lemma cut_cont (d : ℝ) : Continuous (cut d) :=
  (continuous_const.mul (ramp_cont _)).sub (continuous_const.mul (ramp_cont _))

lemma cut_adm {d : ℝ} (hd : 0 < d) (hd' : d < 1) : Admissible d (cut d) := by
  refine ⟨hd, hd', (cut_cont d).continuousOn, ?_, ?_, ?_⟩
  · intro x hx
    have h := hx.2
    unfold cut
    rw [ramp_left (by positivity) (by linarith), ramp_left hd h]
    norm_num
  · intro x hx
    have h : 1+d ≤ x := hx
    unfold cut
    rw [ramp_right (by positivity) (by linarith), ramp_right hd h]
    norm_num
  · intro t ht
    unfold cut
    rw [ramp_symm (by positivity) ht.1, ramp_symm hd ht.1]
    ring

lemma cut_integral_le {d : ℝ} (hd : 0 < d) :
    (∫ x in (1:ℝ)..(1+d), |cut d x| ^ 2) ≤ 49*d := by
  have hle : (∫ x in (1:ℝ)..(1+d), |cut d x| ^ 2) ≤ ∫ _ in (1:ℝ)..(1+d), (49 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((cut_cont d).abs.pow 2 |>.intervalIntegrable _ _) (intervalIntegrable_const)
    intro x _
    change |cut d x| ^ 2 ≤ 49
    obtain ⟨h₁,h₂⟩ := ramp_range (show 0 < d/2 by positivity) x
    obtain ⟨h₃,h₄⟩ := ramp_range hd x
    have h : |cut d x| ≤ 7 := abs_le.mpr ⟨by unfold cut; linarith, by unfold cut; linarith⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)
  simpa [intervalIntegral.integral_const, mul_comm] using hle

lemma hinge_mellin {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : 0 < s.re) :
    HasMellin (fun x => (hinge b x : ℂ)) s ((b : ℂ) ^ (s+1) / (s*(s+1))) := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1)
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ s
  have hsm : -1 < (s-1).re := by simp [Complex.sub_re]; linarith
  have hsp : -1 < s.re := by linarith
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s+1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [Complex.add_re] at hh
    linarith
  have fi : IntervalIntegrable f volume 0 b := intervalIntegral.intervalIntegrable_cpow' hsm
  have gi : IntervalIntegrable g volume 0 b := intervalIntegral.intervalIntegrable_cpow' hsp
  have hh : ∀ x ∈ Ioi (0:ℝ), (x : ℂ) ^ (s-1) • (hinge b x : ℂ) =
      (Ioc 0 b).indicator (fun x => (b : ℂ) * f x - g x) x := by
    intro x hx
    have hx' : 0 < x := hx
    by_cases h : x ≤ b
    · have he := Complex.cpow_add (s-1) 1 (show (x : ℂ) ≠ 0 by exact_mod_cast hx'.ne')
      rw [sub_add_cancel, Complex.cpow_one] at he
      rw [indicator_of_mem (show x ∈ Ioc 0 b from ⟨hx',h⟩)]
      simp only [smul_eq_mul, hinge, max_eq_left (sub_nonneg.mpr h), Complex.ofReal_sub, f, g, he]
      ring
    · rw [indicator_of_notMem (show x ∉ Ioc 0 b from fun hh => h hh.2)]
      simp [hinge, max_eq_right (by linarith : b-x ≤ 0)]
  have hi := ((fi.const_mul (b : ℂ)).sub gi).1
  have hi' : IntegrableOn ((Ioc 0 b).indicator (fun x => (b : ℂ)*f x - g x)) (Ioi 0) := by
    simpa only [IntegrableOn, integrable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self] using hi
  refine ⟨hi'.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (hh x hx).symm), ?_⟩
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi hh, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_sub (fi.const_mul _) gi, intervalIntegral.integral_const_mul]
  have hf : (∫ x in (0:ℝ)..b, f x) = (b : ℂ)^s/s := by
    dsimp [f]
    rw [integral_cpow (Or.inl hsm), sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hs0, sub_zero]
  have hg : (∫ x in (0:ℝ)..b, g x) = (b : ℂ)^(s+1)/(s+1) := by
    dsimp [g]
    rw [integral_cpow (Or.inl hsp), Complex.ofReal_zero, Complex.zero_cpow hs1, sub_zero]
  rw [hf, hg, Complex.cpow_add s 1 (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne'), Complex.cpow_one]
  field_simp
  ring

noncomputable def vert (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ)*Complex.I
noncomputable def pw (b : ℝ) (s : ℂ) : ℂ := Complex.exp ((Real.log b : ℂ)*s)
noncomputable def num (d : ℝ) (s : ℂ) :=
  4 * (pw (1+d/2) (s+1) - pw (1-d/2) (s+1)) - (3/2) * (pw (1+d) (s+1) - pw (1-d) (s+1))

lemma pw_eq {b : ℝ} (hb : 0 < b) (s : ℂ) : pw b s = (b : ℂ)^s := by
  unfold pw
  rw [Complex.cpow_def_of_ne_zero (show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne'), Complex.ofReal_log hb.le]

lemma ramp_mellin {d : ℝ} {s : ℂ} (hd : d < 1) (hs : 0 < s.re) (hp : 0 < d) :
    HasMellin (fun x => (ramp d x : ℂ)) s
      ((pw (1+d) (s+1) - pw (1-d) (s+1)) / (s*(s+1)*(2*(d : ℂ)))) := by
  obtain ⟨ha, he⟩ := hinge_mellin (by linarith : 0 < 1+d) hs
  obtain ⟨hb, hf⟩ := hinge_mellin (by linarith : 0 < 1-d) hs
  obtain ⟨hc,hg⟩ := hasMellin_sub ha hb
  change MellinConvergent (fun x => (hinge (1+d) x : ℂ) - (hinge (1-d) x : ℂ)) s at hc
  change mellin (fun x => (hinge (1+d) x : ℂ) - (hinge (1-d) x : ℂ)) s = _ at hg
  simp only [ramp, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  refine ⟨hc.div_const _, ?_⟩
  rw [mellin_div_const, hg, he, hf, pw_eq (by linarith : 0 < 1+d), pw_eq (by linarith : 0 < 1-d),
    ← sub_div, div_div]

lemma vert_add_ne {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : vert σ t + 1 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp [vert, Complex.add_re, Complex.mul_re] at hh
  linarith

lemma spec_formula {d σ t : ℝ} (hd : 0 < d) (hd' : d < 1) (hσ : 0 < σ) :
    spectralValue σ (cut d) t = ‖num d (vert σ t)‖ / ‖(d : ℂ) * (vert σ t + 1)‖ := by
  let s := vert σ t
  have hs : 0 < s.re := by simpa [s, vert, Complex.add_re, Complex.mul_re] using hσ
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have h1 : s+1 ≠ 0 := vert_add_ne hσ t
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨ha,he⟩ := ramp_mellin (by linarith : d/2 < 1) hs (by positivity)
  obtain ⟨hb,hf⟩ := ramp_mellin hd' hs hd
  have h := (hasMellin_sub (ha.const_smul (4:ℂ)) (hb.const_smul (3:ℂ))).2
  simp only [smul_eq_mul] at h
  have h4 : mellin (fun x => 4 * (ramp (d/2) x : ℂ)) s = 4 * mellin (fun x => (ramp (d/2) x : ℂ)) s :=
    mellin_const_smul _ _ (4:ℂ)
  have h3 : mellin (fun x => 3 * (ramp d x : ℂ)) s = 3 * mellin (fun x => (ramp d x : ℂ)) s :=
    mellin_const_smul _ _ (3:ℂ)
  have hh : s * mellin (fun x => (cut d x : ℂ)) s = num d s / ((d : ℂ)*(s+1)) := by
    simp only [cut, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [h, h4, h3, he, hf]
    unfold num
    push_cast
    field_simp
  change ‖s‖ * ‖mellin (fun x => (cut d x : ℂ)) s‖ = _
  rw [← norm_mul, hh, norm_div]

lemma pow_limit (σ a : ℝ) :
    Tendsto (fun d : ℝ => pw (1+a*d) (vert σ (Real.pi/d)+1)) (𝓝[>] 0)
      (𝓝 (Complex.exp ((a : ℂ)*Real.pi*Complex.I))) := by
  have hder : HasDerivAt (fun d : ℝ => Real.log (1+a*d)) a 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul a).const_add 1).log (by simp)
  have hlog : Tendsto (fun d : ℝ => Real.log (1+a*d)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hder.continuousAt.continuousWithinAt.tendsto (s := Ioi 0)
  have hrat : Tendsto (fun d : ℝ => Real.log (1+a*d)/d) (𝓝[>] 0) (𝓝 a) := by
    simpa [div_eq_mul_inv, mul_comm] using hder.tendsto_slope_zero_right
  have h₁ := (Complex.continuous_ofReal.tendsto 0).comp hlog
  have h₂ := (Complex.continuous_ofReal.tendsto a).comp hrat
  have hh := (h₁.mul_const ((σ : ℂ)+1)).add ((h₂.mul_const (Real.pi : ℂ)).mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_mul, zero_add] at hh
  apply (Complex.continuous_exp.tendsto _).comp
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with d hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show 0 < d from hd).ne'
  simp only [Function.comp_apply, Complex.ofReal_div, vert]
  field_simp
  ring

lemma num_limit (σ : ℝ) : Tendsto (fun d : ℝ => num d (vert σ (Real.pi/d))) (𝓝[>] 0)
    (𝓝 (8*Complex.I)) := by
  have h₁ : Tendsto (fun d : ℝ => pw (1+d/2) (vert σ (Real.pi/d)+1)) (𝓝[>] 0) (𝓝 Complex.I) := by
    convert pow_limit σ (1/2) using 1
    · funext d; congr 1; ring
    · push_cast
      rw [show (1/2:ℂ)*↑Real.pi*Complex.I = ↑Real.pi/2*Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  have h₂ : Tendsto (fun d : ℝ => pw (1-d/2) (vert σ (Real.pi/d)+1)) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
    convert pow_limit σ (-1/2) using 1
    · funext d; congr 1; ring
    · push_cast
      rw [show (-1/2:ℂ)*↑Real.pi*Complex.I = -↑Real.pi/2*Complex.I by ring, Complex.exp_neg_pi_div_two_mul_I]
  have h₃ : Tendsto (fun d : ℝ => pw (1+d) (vert σ (Real.pi/d)+1)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using pow_limit σ 1
  have h₄ : Tendsto (fun d : ℝ => pw (1-d) (vert σ (Real.pi/d)+1)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [sub_eq_add_neg] using pow_limit σ (-1)
  convert ((h₁.sub h₂).const_mul (4:ℂ)).sub ((h₃.sub h₄).const_mul (3/2:ℂ)) using 1
  congr 1
  ring

lemma denom_limit (σ : ℝ) : Tendsto (fun d : ℝ => (d : ℂ)*(vert σ (Real.pi/d)+1)) (𝓝[>] 0)
    (𝓝 ((Real.pi:ℂ)*Complex.I)) := by
  have h : Continuous (fun d : ℝ => (d : ℂ)*((σ : ℂ)+1) + (Real.pi:ℂ)*Complex.I) := by fun_prop
  have hh := h.continuousAt (x := (0:ℝ)) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  simp only [Complex.ofReal_zero, zero_mul, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with d hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (show 0 < d from hd).ne'
  simp only [vert, Complex.ofReal_div]
  field_simp
  ring

lemma pw_norm (b σ t : ℝ) : ‖pw b (vert σ t+1)‖ = Real.exp (Real.log b * (σ+1)) := by
  simp [pw, Complex.norm_exp, vert, Complex.mul_re, Complex.add_re]

lemma num_bound (d σ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖num d (vert σ t)‖ ≤ C := by
  refine ⟨4 * (Real.exp (Real.log (1+d/2)*(σ+1)) + Real.exp (Real.log (1-d/2)*(σ+1))) +
    (3/2) * (Real.exp (Real.log (1+d)*(σ+1)) + Real.exp (Real.log (1-d)*(σ+1))), by positivity, ?_⟩
  intro t
  unfold num
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, show ‖(4:ℂ)‖ = 4 by norm_num, ← pw_norm (1+d/2) σ t, ← pw_norm (1-d/2) σ t]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
  · rw [norm_mul, show ‖(3/2:ℂ)‖ = 3/2 by norm_num [norm_div], ← pw_norm (1+d) σ t, ← pw_norm (1-d) σ t]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)

lemma spec_max {d σ T t₀ : ℝ} (hd : 0 < d) (hd' : d < 1) (hσ : 0 < σ) (ht₀ : T ≤ t₀)
    (hpos : 0 < spectralValue σ (cut d) t₀) :
    ∃ e, IsGreatest (spectralValue σ (cut d) '' Ici T) e := by
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hnz (t : ℝ) : ‖(d : ℂ)*(vert σ t+1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mul_ne_zero hdc (vert_add_ne hσ t))
  have hcont : Continuous (spectralValue σ (cut d)) := by
    rw [show spectralValue σ (cut d) = (fun t => ‖num d (vert σ t)‖ / ‖(d : ℂ)*(vert σ t+1)‖) from
      funext fun t => spec_formula hd hd' hσ]
    have hc : Continuous (fun t => ‖(d : ℂ)*(vert σ t+1)‖) := by unfold vert; fun_prop
    exact Continuous.div (by unfold num vert pw; fun_prop) hc hnz
  obtain ⟨C, hC, hbound⟩ := num_bound d σ
  let p := spectralValue σ (cut d) t₀
  let B := max t₀ (C/(d*p)+1)
  have hB : t₀ ≤ B := le_max_left _ _
  have htail : ∀ t ≥ B, spectralValue σ (cut d) t ≤ p := by
    intro t ht
    have h : C/(d*p)+1 ≤ t := (le_max_right t₀ (C/(d*p)+1)).trans ht
    have hdp : 0 < d*p := mul_pos hd hpos
    have ht' : C/(d*p) ≤ t := by linarith
    have htc : 0 ≤ t := (div_nonneg hC hdp.le).trans ht'
    have hnorm : t ≤ ‖vert σ t+1‖ := by
      simpa [vert, Complex.add_im, Complex.mul_im, abs_of_nonneg htc] using Complex.abs_im_le_norm (vert σ t+1)
    have hn : C ≤ ‖(d : ℂ)*(vert σ t+1)‖ * p := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      calc
        C ≤ t*(d*p) := (div_le_iff₀ hdp).1 ht'
        _ = (d*t)*p := by ring
        _ ≤ (d*‖vert σ t+1‖)*p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hd.le) hpos.le
    rw [spec_formula hd hd' hσ]
    exact (div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero hdc (vert_add_ne hσ t)))).2
      (by rw [mul_comm]; exact (hbound t).trans hn)
  obtain ⟨m, hm, hmax⟩ := (isCompact_Icc (a := T) (b := B)).exists_isMaxOn ⟨t₀, ht₀, hB⟩ hcont.continuousOn
  refine ⟨_, ⟨m, hm.1, rfl⟩, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  by_cases hh : t ≤ B
  · exact hmax ⟨ht, hh⟩
  · exact (htail t (le_of_lt (lt_of_not_ge hh))).trans (hmax ⟨ht₀,hB⟩)

lemma small_values (T σ : ℝ) (hT : 0 < T) (hσ : 0 < σ) (r : ℝ) (hr : 0 < r) :
    ∃ q ∈ quotientValues T σ, q < r := by
  have hn : ‖(Real.pi:ℂ)*Complex.I‖ = Real.pi := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hnum : ‖(8:ℂ)*Complex.I‖ = 8 := by norm_num [norm_mul]
  have hlim : Tendsto (fun d : ℝ => ‖num d (vert σ (Real.pi/d))‖ / ‖(d : ℂ)*(vert σ (Real.pi/d)+1)‖)
      (𝓝[>] 0) (𝓝 (8/Real.pi)) := by
    have hne : ‖(Real.pi:ℂ)*Complex.I‖ ≠ 0 := hn.trans_ne Real.pi_pos.ne'
    have hh := (num_limit σ).norm.div (denom_limit σ).norm hne
    rw [hn, hnum] at hh
    exact hh
  have hev := hlim.eventually (Ioi_mem_nhds (show (3:ℝ)/2 < 8/Real.pi from
    (lt_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_le_four])))
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d < min 1 (min (Real.pi/T) (r/196)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hds, hd, hval⟩ := (hsmall.and (hpos.and hev)).exists
  have hd' := (lt_min_iff.mp hds).1
  obtain ⟨hdt, hdr⟩ := lt_min_iff.mp (lt_min_iff.mp hds).2
  have hfreq : T ≤ Real.pi/d := (le_div_iff₀ hd).2 (by
    have h := (lt_div_iff₀ hT).1 hdt
    linarith [mul_comm d T])
  have hv : (3:ℝ)/2 < spectralValue σ (cut d) (Real.pi/d) := by
    rw [spec_formula hd hd' hσ]
    exact hval
  obtain ⟨e, he⟩ := spec_max hd hd' hσ hfreq (by linarith)
  have he' : (3:ℝ)/2 < e := hv.trans_le (he.2 ⟨Real.pi/d, hfreq, rfl⟩)
  have hsq : (1:ℝ)/4 ≤ (1-e)^2 := by nlinarith [sq_nonneg (e-3/2)]
  refine ⟨_, ⟨d, cut d, e, cut_adm hd hd', he, by linarith, rfl⟩, ?_⟩
  apply (div_lt_iff₀ (by linarith : 0 < (1-e)^2)).2
  calc
    _ ≤ 49*d := cut_integral_le hd
    _ < r*(1/4) := by linarith
    _ ≤ r*(1-e)^2 := mul_le_mul_of_nonneg_left hsq hr.le

end OMA.MellinCutoff

theorem OMA.solution : type_of% @OMA.S_mo_285670.main := by
  intro T σ hT hσ _
  refine ⟨⟨fun q hq => (OMA.MellinCutoff.quotient_pos hq).le, ?_⟩,
    fun h => (lt_irrefl 0) (OMA.MellinCutoff.quotient_pos h)⟩
  intro r hr
  by_contra! hn
  obtain ⟨q, hq, hqr⟩ := OMA.MellinCutoff.small_values T σ hT hσ r hn
  exact (not_lt_of_ge (hr hq)) hqr
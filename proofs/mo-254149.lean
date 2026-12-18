import OMAStatements.S_mo_254149

namespace OMA.Mo254149

open OMA.S_mo_254149 Set Filter MeasureTheory Function Real
open scoped Topology ENNReal

private theorem base_norm {α M : ℝ} {f : ℝ → ℂ} (hf : HolderBound α f M) (x : ℝ) :
    ‖f x‖ ≤ M := by
  simpa using hf.2.2.1 0 (Nat.zero_le _) x

private theorem norm_diff {α M : ℝ} {f : ℝ → ℂ} (hf : HolderBound α f M) (hα : 1 ≤ α) :
    ∀ x y : ℝ, ‖f x - f y‖ ≤ M * |x - y| := by
  have hk : 1 ≤ ⌊α⌋₊ := Nat.le_floor (by simpa using hα)
  have hc : ContDiff ℝ 1 f := hf.2.1.of_le (by exact_mod_cast hk)
  have hb (x : ℝ) : ‖deriv f x‖ ≤ M := by
    simpa using hf.2.2.1 1 hk x
  intro x y
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hc.differentiable one_ne_zero x) (fun x _ => hb x) (mem_univ y) (mem_univ x)

private theorem deriv_diff {α M : ℝ} {f : ℝ → ℂ} (hf : HolderBound α f M) (hα : 1 < α) :
    ∀ x y : ℝ, ‖deriv f x - deriv f y‖ ≤ M * |x - y| ^ (min α 2 - 1) := by
  by_cases h₂ : α < 2
  · have hk : ⌊α⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.2 (by norm_num; exact ⟨hα.le, h₂⟩)
    intro x y
    have H := hf.2.2.2
    rw [hk] at H
    simpa [min_eq_left h₂.le] using H (by simpa using sub_pos.mpr hα) x y
  · have hk : 2 ≤ ⌊α⌋₊ := Nat.le_floor (by simpa using le_of_not_gt h₂)
    have hc : ContDiff ℝ 2 f := hf.2.1.of_le (by exact_mod_cast hk)
    have hd : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f from hc).deriv' 
    have hb (x : ℝ) : ‖deriv (deriv f) x‖ ≤ M := by
      simpa [iteratedDeriv_succ] using hf.2.2.1 2 hk x
    intro x y
    simpa [min_eq_right (le_of_not_gt h₂), show (2 : ℝ) - 1 = 1 by norm_num] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd.differentiable one_ne_zero x) (fun x _ => hb x) (mem_univ y) (mem_univ x)

private theorem upper {p α : ℝ} (hp : 1 ≤ p) (hα : 1 / p < α) :
    ∃ C > (0 : ℝ), ∀ (f : ℝ → ℂ) (M : ℝ), 0 ≤ M → HolderBound α f M →
      besovEnergy p f ≤ ENNReal.ofReal ((C * M) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let b : ℝ := if α < 1 then α else if p = 1 then min α 2 else 1
  have hb : 1 / p < b := by
    dsimp [b]
    split
    · exact hα
    · split
      · rename_i h
        simp [h] at hα ⊢
        exact hα
      · rename_i h
        exact (div_lt_iff₀ hp0).2 (by simpa using lt_of_le_of_ne hp (Ne.symm h))
  have hpow : -1 < b * p - 2 := by
    linarith [(div_lt_iff₀ hp0).1 hb]
  let K : ℝ≥0∞ := ∫⁻ h : ℝ in Ioo 0 1, ENNReal.ofReal (h ^ (b * p - 2))
  have hK : K ≠ ⊤ := by
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hpow).lintegral_lt_top.ne
  let C : ℝ := (1 + 2 ^ p * K.toReal) ^ (1 / p)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun f M hM hf => ?_⟩
  have hLip : ∀ h : ℝ, 0 < h → h < 1 → ∀ x : ℝ,
      ‖secondDiff f h x‖ ≤ 2 * M * h ^ b := by
    -- The three bounds used for the second difference have exponents α, min α 2, and 1.
    unfold b
    split
    · rename_i ha
      have ha0 : 0 < α := (one_div_pos.mpr hp0).trans hα
      have hfloor : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr ha
      intro h hh _ x
      have hD (z : ℝ) : ‖f (z + h) - f z‖ ≤ M * h ^ α := by
        have H := hf.2.2.2
        rw [hfloor] at H
        simpa [show z + h - z = h by ring, abs_of_pos hh] using H (by simpa using ha0) (z + h) z
      unfold secondDiff
      exact (norm_sub_le _ _).trans (by linarith [hD (x + h), hD x])
    · rename_i ha
      split
      · rename_i heq
        have ha' : 1 < α := by simpa [heq] using hα
        have hk : 1 ≤ ⌊α⌋₊ := Nat.le_floor (by simpa using ha'.le)
        have hc : ContDiff ℝ 1 f := hf.2.1.of_le (by exact_mod_cast hk)
        have hD := deriv_diff hf ha'
        intro h hh _ x
        let g : ℝ → ℂ := fun z => f (z + h) - f z
        have hg (z : ℝ) : HasDerivAt g (deriv f (z + h) - deriv f z) z := by
          have h₁ : HasDerivAt (fun y => f (y + h)) (deriv f (z + h)) z := by
            have hshift : HasDerivAt (fun y : ℝ => y + h) 1 z :=
              (hasDerivAt_id z).add_const h
            have H : HasDerivAt (f ∘ fun y : ℝ => y + h)
                ((1 : ℝ) • deriv f (z + h)) z :=
              ((hc.differentiable one_ne_zero (z + h)).hasDerivAt).scomp z hshift
            rw [one_smul] at H
            exact H
          exact h₁.sub ((hc.differentiable one_ne_zero z).hasDerivAt)
        have hG (z : ℝ) : ‖deriv g z‖ ≤ M * h ^ (min α 2 - 1) := by
          rw [(hg z).deriv]
          simpa [show z + h - z = h by ring, abs_of_pos hh] using hD (z + h) z
        have H := convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun z _ => (hg z).differentiableAt) (fun z _ => hG z)
          (mem_univ x) (mem_univ (x + h))
        change ‖g (x + h) - g x‖ ≤ _
        simp only [show x + h - x = h by ring, Real.norm_eq_abs, abs_of_pos hh] at H
        rw [← show min α 2 - 1 + 1 = min α 2 by ring, rpow_add_one hh.ne']
        exact H.trans (by nlinarith [mul_nonneg (mul_nonneg hM (rpow_nonneg hh.le (min α 2 - 1))) hh.le])
      · intro h hh _ x
        have hD := norm_diff hf (le_of_not_gt ha)
        have H := norm_sub_le (f (x + h + h) - f (x + h)) (f (x + h) - f x)
        have H₁ := hD (x + h + h) (x + h)
        have H₂ := hD (x + h) x
        unfold secondDiff
        rw [rpow_one]
        simp only [add_sub_cancel_left, abs_of_pos hh] at H₁ H₂
        linarith
  have hL : (∫⁻ x : ℝ in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖f x‖ ^ p)) ≤ ENNReal.ofReal (M ^ p) := by
    calc
      _ ≤ ∫⁻ _ : ℝ in Ioc (0 : ℝ) 1, ENNReal.ofReal (M ^ p) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal
          (rpow_le_rpow (norm_nonneg _) (base_norm hf x) hp0.le)
      _ = _ := by simp
  have hD : (∫⁻ h : ℝ in Ioo 0 1, ENNReal.ofReal (h⁻¹ ^ 2) *
      ∫⁻ x : ℝ in Ioc 0 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p)) ≤
      ENNReal.ofReal ((2 * M) ^ p) * K := by
    calc
      _ ≤ ∫⁻ h : ℝ in Ioo 0 1, ENNReal.ofReal ((2 * M) ^ p) *
          ENNReal.ofReal (h ^ (b * p - 2)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
        have hinner : (∫⁻ x : ℝ in Ioc 0 1, ENNReal.ofReal (‖secondDiff f h x‖ ^ p)) ≤
            ENNReal.ofReal ((2 * M * h ^ b) ^ p) := by
          calc
            _ ≤ ∫⁻ _ : ℝ in Ioc 0 1, ENNReal.ofReal ((2 * M * h ^ b) ^ p) :=
              lintegral_mono fun x => ENNReal.ofReal_le_ofReal
                (rpow_le_rpow (norm_nonneg _) (hLip h hh.1 hh.2 x) hp0.le)
            _ = _ := by simp
        apply (mul_le_mul_right hinner _).trans_eq
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (rpow_nonneg (by positivity) _)]
        congr 1
        have hnon : 0 ≤ h := hh.1.le
        rw [mul_rpow (by positivity) (rpow_nonneg hnon _), ← rpow_mul hnon,
          inv_pow, ← rpow_natCast, ← rpow_neg hnon, mul_left_comm, ← rpow_add hh.1]
        congr 2
        ring
      _ = _ := lintegral_const_mul _ (by fun_prop)
  have H := add_le_add hL hD
  rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul (rpow_nonneg (by positivity) _),
    ← ENNReal.ofReal_add (rpow_nonneg hM _) (by positivity)] at H
  apply H.trans_eq
  congr 1
  have he : C ^ p = 1 + 2 ^ p * K.toReal := by
    dsimp [C]
    rw [← rpow_mul (by positivity : 0 ≤ 1 + 2 ^ p * K.toReal),
      one_div_mul_cancel hp0.ne', rpow_one]
  rw [mul_rpow hC.le hM, he, mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hM]
  ring


private noncomputable def unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

local instance : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure]⟩

private noncomputable def mode (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * π * m * x) * Complex.I)

private theorem mode_continuous (m : ℤ) : Continuous (mode m) := by unfold mode; fun_prop

private theorem mode_norm (m : ℤ) (x : ℝ) : ‖mode m x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem mode_add (m : ℤ) (x y : ℝ) : mode m (x + y) = mode m x * mode m y := by
  rw [mode, mode, mode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem mode_mul (m n : ℤ) (x : ℝ) : mode m x * mode n x = mode (m + n) x := by
  rw [mode, mode, mode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem mode_zero (x : ℝ) : mode 0 x = 1 := by simp [mode]

private theorem mode_periodic (m : ℤ) : Periodic (mode m) 1 := by
  intro x
  rw [mode_add]
  have h : mode m 1 = 1 := by
    unfold mode
    have hm : Complex.exp ((m : ℂ) * (2 * π * Complex.I)) = 1 := by
      rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    convert hm using 1
    congr 1
    push_cast
    ring
  rw [h, mul_one]

private theorem mode_integral (m : ℤ) :
    (∫ x, mode m x ∂unitMeasure) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, mode_zero]
  · rw [if_neg hm]
    change (∫ x in Ioc (0 : ℝ) 1, mode m x) = 0
    rw [← intervalIntegral.integral_of_le zero_le_one]
    let c : ℂ := ↑(2 * π * (m : ℝ)) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero
        (mul_ne_zero two_ne_zero pi_ne_zero) (Int.cast_ne_zero.mpr hm))) Complex.I_ne_zero
    have he : mode m = fun x : ℝ => Complex.exp (c * x) := by
      funext x
      dsimp [mode, c]
      push_cast
      ring
    have hP := mode_periodic m 0
    rw [zero_add, he] at hP
    change Complex.exp (c * ((1 : ℝ) : ℂ)) = Complex.exp (c * ((0 : ℝ) : ℂ)) at hP
    rw [he, integral_exp_mul_complex hc, hP, sub_self, zero_div]

private noncomputable def coefficient (f : ℝ → ℂ) (m : ℤ) : ℂ :=
  ∫ x, f x * mode (-m) x ∂unitMeasure

private theorem on_unit_integrable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : Integrable f unitMeasure :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem coefficient_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (m : ℤ) :
    coefficient (fun x => f x - g x) m = coefficient f m - coefficient g m := by
  simp only [coefficient, sub_mul]
  exact integral_sub (on_unit_integrable (hf.mul (mode_continuous _)))
    (on_unit_integrable (hg.mul (mode_continuous _)))

private theorem periodic_integral_shift {f : ℝ → ℂ} (hf : Periodic f 1) (h : ℝ) :
    (∫ x, f (x + h) ∂unitMeasure) = ∫ x, f x ∂unitMeasure := by
  simp only [unitMeasure, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 h]
  simpa using hf.intervalIntegral_add_eq h 0

private theorem coefficient_shift {f : ℝ → ℂ} (hf : Periodic f 1) (h : ℝ) (m : ℤ) :
    coefficient (fun x => f (x + h)) m = mode m h * coefficient f m := by
  unfold coefficient
  have hpf : Periodic (fun x => f x * mode (-m) x) 1 := fun x => by
    change f (x + 1) * mode (-m) (x + 1) = f x * mode (-m) x
    rw [hf x, mode_periodic (-m) x]
  rw [← periodic_integral_shift hpf h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mode_add]
  have hcancel : mode m h * mode (-m) h = 1 := by rw [mode_mul, add_neg_cancel, mode_zero]
  calc
    _ = (mode m h * mode (-m) h) * (f (x + h) * mode (-m) x) := by rw [hcancel, one_mul]
    _ = _ := by ac_rfl

private theorem diff_coefficient {f : ℝ → ℂ} (hf : Continuous f) (hp : Periodic f 1)
    (h : ℝ) (m : ℤ) :
    coefficient (secondDiff f h) m = (mode m h - 1) ^ 2 * coefficient f m := by
  let g : ℝ → ℂ := fun x => f (x + h)
  have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
  have hgg : Continuous (fun x => g (x + h)) := hg.comp (continuous_id.add continuous_const)
  have hgp : Periodic g 1 := by
    intro x
    dsimp [g]
    rw [add_right_comm, hp]
  change coefficient (fun x => (g (x + h) - g x) - (g x - f x)) m = _
  have hD₁ : Continuous (fun x => g (x + h) - g x) := hgg.sub hg
  have hD₂ : Continuous (fun x => g x - f x) := hg.sub hf
  rw [coefficient_sub hD₁ hD₂, coefficient_sub hgg hg, coefficient_sub hg hf, coefficient_shift hgp]
  have he : coefficient g m = mode m h * coefficient f m :=
    coefficient_shift hp h m
  rw [he]
  ring

private theorem coefficient_power_le {f : ℝ → ℂ} (hf : Continuous f) {p : ℝ} (hp : 1 ≤ p)
    (m : ℤ) :
    ENNReal.ofReal (‖coefficient f m‖ ^ p) ≤
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂unitMeasure := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 : ‖coefficient f m‖ ≤ ∫ x, ‖f x‖ ∂unitMeasure := by
    unfold coefficient
    simpa [norm_mul, mode_norm] using
      (norm_integral_le_integral_norm (μ := unitMeasure) (fun x => f x * mode (-m) x))
  have hcont : Continuous (fun x : ℝ => ‖f x‖ ^ p) :=
    hf.norm.rpow_const fun _ => Or.inr hp0.le
  have hi := on_unit_integrable hcont
  have hc : Continuous (fun t : ℝ => t ^ p) :=
    continuous_id.rpow_const fun _ => Or.inr hp0.le
  have h2 := (convexOn_rpow hp).map_integral_le hc.continuousOn isClosed_Ici (ae_of_all _ fun x => show ‖f x‖ ∈ Ici 0 from norm_nonneg _)
    (on_unit_integrable hf.norm) hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal ((rpow_le_rpow (norm_nonneg _) h1 hp0.le).trans h2)


private def frequency (j : ℕ) : ℤ := (4 : ℤ) ^ j

private theorem frequency_pos (j : ℕ) : 0 < (frequency j : ℝ) := by
  unfold frequency
  push_cast
  positivity

private theorem frequency_mono : StrictMono (fun j : ℕ => (frequency j : ℝ)) := by
  intro i j hij
  simp only [frequency, Int.cast_pow, Int.cast_ofNat]
  exact pow_lt_pow_right₀ (by norm_num) hij

private theorem frequency_injective : Injective frequency := by
  intro i j h
  exact frequency_mono.injective (by exact_mod_cast h)

private def band (j : ℕ) : Set ℝ :=
  Ioc (1 / (4 * (frequency j : ℝ))) (1 / (2 * (frequency j : ℝ)))

private theorem band_sub (j : ℕ) : band j ⊆ Ioo 0 1 := by
  intro h hh
  have hj : 1 ≤ (frequency j : ℝ) := by
    unfold frequency
    push_cast
    exact one_le_pow₀ (by norm_num)
  exact ⟨(by positivity : 0 < 1 / (4 * (frequency j : ℝ))).trans hh.1,
    hh.2.trans_lt ((div_lt_iff₀ (by positivity)).2 (by linarith))⟩

private theorem band_disjoint {i j : ℕ} (hij : i ≠ j) : Disjoint (band i) (band j) := by
  have aux {a b : ℕ} (hab : a < b) :
      1 / (2 * (frequency b : ℝ)) ≤ 1 / (4 * (frequency a : ℝ)) := by
    have H := frequency_mono.monotone (Nat.succ_le_iff.mpr hab)
    have he : (frequency (a + 1) : ℝ) = 4 * (frequency a : ℝ) := by
      simp only [frequency, pow_succ, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_comm]
    rw [he] at H
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) (frequency_pos a))
    linarith [frequency_pos a]
  refine Set.disjoint_left.2 fun h hi hj => ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hi.1.not_ge (hj.2.trans (aux hlt))
  · exact hj.1.not_ge (hi.2.trans (aux hgt))

private theorem band_mode_norm {j : ℕ} {h : ℝ} (hh : h ∈ band j) :
    1 ≤ ‖mode (frequency j) h - 1‖ := by
  let a : ℝ := (frequency j : ℝ)
  have h₁ : 1 / (4 * a) < h := hh.1
  have h₂ : h ≤ 1 / (2 * a) := hh.2
  have hL := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (frequency_pos j))).mp h₁
  have hR := (le_div_iff₀ (mul_pos two_pos (frequency_pos j))).mp h₂
  have hangle₁ : π / 2 ≤ 2 * π * a * h := by
    nlinarith [mul_le_mul_of_nonneg_right hL.le pi_pos.le]
  have hangle₂ : 2 * π * a * h ≤ 3 * π / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hR pi_pos.le, pi_pos]
  have hc : cos (2 * π * a * h) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hangle₁ (by linarith)
  have hreal : (mode (frequency j) h - 1).re = cos (2 * π * a * h) - 1 := by
    simp only [Complex.sub_re, Complex.one_re, mode, Complex.exp_ofReal_mul_I_re, a]
  calc
    1 ≤ |(mode (frequency j) h - 1).re| := by
      rw [hreal, abs_of_nonpos (by linarith)]
      linarith
    _ ≤ _ := Complex.abs_re_le_norm _

private theorem band_energy {p : ℝ} {f : ℝ → ℂ} (hp : 1 ≤ p)
    (hf : Continuous f) (hfp : Periodic f 1) (j : ℕ) :
    ENNReal.ofReal ((frequency j : ℝ) * ‖coefficient f (frequency j)‖ ^ p) ≤
      ∫⁻ h : ℝ in band j, ENNReal.ofReal (h⁻¹ ^ 2) *
        ∫⁻ x, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) ∂unitMeasure := by
  let a : ℝ := (frequency j : ℝ)
  let c : ℝ := ‖coefficient f (frequency j)‖ ^ p
  have ha : 0 < a := frequency_pos j
  have hc : 0 ≤ c := rpow_nonneg (norm_nonneg _) _
  have hVol : volume (band j) = ENNReal.ofReal (1 / (4 * a)) := by
    rw [band, Real.volume_Ioc]
    congr 1
    change 1 / (2 * a) - 1 / (4 * a) = 1 / (4 * a)
    field_simp [ha.ne']
    all_goals ring
  calc
    _ = ∫⁻ _ : ℝ in band j, ENNReal.ofReal ((2 * a) ^ 2 * c) := by
      rw [lintegral_const, Measure.restrict_apply_univ, hVol, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change a * c = (2 * a) ^ 2 * c * (1 / (4 * a))
      field_simp [ha.ne']
      all_goals ring
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet (band j) from measurableSet_Ioc)] with h hh
      have hpos : 0 < h := (band_sub j hh).1
      have hle : h ≤ (2 * a)⁻¹ := by simpa only [one_div] using hh.2
      have hinv : 2 * a ≤ h⁻¹ := by
        have H := inv_anti₀ hpos hle
        rwa [inv_inv] at H
      have hpow : ENNReal.ofReal ((2 * a) ^ 2) ≤ ENNReal.ofReal (h⁻¹ ^ 2) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hinv _)
      have hdiff : Continuous (secondDiff f h) := by unfold secondDiff; fun_prop
      have hA := coefficient_power_le hdiff hp (frequency j)
      rw [diff_coefficient hf hfp, norm_mul, norm_pow] at hA
      have hA' : ENNReal.ofReal c ≤ ENNReal.ofReal ((‖mode (frequency j) h - 1‖ ^ 2 *
          ‖coefficient f (frequency j)‖) ^ p) := by
        apply ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) _
          (zero_le_one.trans hp))
        have H := pow_le_pow_left₀ zero_le_one (band_mode_norm hh) 2
        exact (by simpa only [one_pow, one_mul] using
          mul_le_mul_of_nonneg_right H (norm_nonneg (coefficient f (frequency j))))
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' hpow (hA'.trans hA)

private theorem sum_coefficients_lower {p : ℝ} {f : ℝ → ℂ} (hp : 1 ≤ p)
    (hf : Continuous f) (hfp : Periodic f 1) (N : ℕ) :
    ENNReal.ofReal (∑ j ∈ Finset.range N,
      (frequency j : ℝ) * ‖coefficient f (frequency j)‖ ^ p) ≤ besovEnergy p f := by
  let g : ℝ → ℝ≥0∞ := fun h => ENNReal.ofReal (h⁻¹ ^ 2) *
    ∫⁻ x, ENNReal.ofReal (‖secondDiff f h x‖ ^ p) ∂unitMeasure
  have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint band :=
    fun _ _ _ _ hij => band_disjoint hij
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (frequency_pos j).le
    (rpow_nonneg (norm_nonneg _) _))]
  calc
    _ ≤ ∑ j ∈ Finset.range N, ∫⁻ h in band j, g h :=
      Finset.sum_le_sum fun j _ => band_energy hp hf hfp j
    _ = ∫⁻ h in ⋃ j ∈ (Finset.range N), band j, g h := by
      rw [lintegral_biUnion_finset hd (fun j _ => measurableSet_Ioc)]
    _ ≤ ∫⁻ h in Ioo 0 1, g h :=
      lintegral_mono_set (iUnion₂_subset fun j _ => band_sub j)
    _ ≤ _ := by unfold besovEnergy; exact le_add_of_nonneg_left zero_le


private theorem mode_derivative (m : ℤ) (x : ℝ) :
    HasDerivAt (mode m) ((↑(2 * π * (m : ℝ)) * Complex.I) * mode m x) x := by
  let a : ℂ := ↑(2 * π * (m : ℝ)) * Complex.I
  have he (t : ℝ) : a * (t : ℂ) = ↑(2 * π * (m : ℝ) * t) * Complex.I := by
    dsimp [a]
    push_cast
    ring
  have hlinear : HasDerivAt (fun t : ℂ => a * t) a (x : ℂ) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (x : ℂ)).const_mul a
  have H := ((Complex.hasDerivAt_exp (a * (x : ℂ))).comp (x : ℂ) hlinear).comp_ofReal
  convert H using 1
  · ext t
    simp [mode, Function.comp_apply, he]
  · change a * mode m x = Complex.exp (a * (x : ℂ)) * a
    rw [he]
    exact mul_comm _ _

private theorem mode_lipschitz (j : ℕ) (x y : ℝ) :
    ‖mode (frequency j) x - mode (frequency j) y‖ ≤
      2 * π * (frequency j : ℝ) * |x - y| := by
  have hD (z : ℝ) : ‖deriv (mode (frequency j)) z‖ ≤ 2 * π * (frequency j : ℝ) := by
    rw [(mode_derivative _ z).deriv, norm_mul, norm_mul, mode_norm, Complex.norm_I,
      mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (mul_nonneg zero_le_two pi_pos.le) (frequency_pos j).le
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (mode_derivative _ z).differentiableAt) (fun z _ => hD z)
    (mem_univ y) (mem_univ x)

private theorem frequency_rpow (j : ℕ) (b : ℝ) :
    (frequency j : ℝ) ^ b = (4 : ℝ) ^ ((j : ℝ) * b) := by
  rw [frequency, Int.cast_pow, Int.cast_ofNat, ← rpow_natCast, ← rpow_mul (by norm_num)]

private theorem frequency_add (i j : ℕ) :
    (frequency (i + j) : ℝ) = (frequency i : ℝ) * (frequency j : ℝ) := by
  simp only [frequency, pow_add, Int.cast_mul]

private theorem geometric_bound {b : ℝ} (hb : 0 < b) (s : Finset ℕ) :
    ∑ j ∈ s, (frequency j : ℝ) ^ (-b) ≤ ((1 - (4 : ℝ) ^ (-b))⁻¹) := by
  have h0 : 0 ≤ (4 : ℝ) ^ (-b) := rpow_nonneg (by norm_num) _
  have h1 : (4 : ℝ) ^ (-b) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hb)
  have he (j : ℕ) : (frequency j : ℝ) ^ (-b) = ((4 : ℝ) ^ (-b)) ^ j := by
    rw [frequency_rpow, mul_comm, rpow_mul (by norm_num), rpow_natCast]
  simp only [he]
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum s (fun _ _ => by positivity)

private noncomputable def lacunary (b : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, ↑((frequency j : ℝ) ^ (-b)) * mode (frequency j) x

private theorem lacunary_continuous (b : ℝ) (N : ℕ) : Continuous (lacunary b N) := by
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (mode_continuous _)

private theorem lacunary_periodic (b : ℝ) (N : ℕ) : Periodic (lacunary b N) 1 := by
  intro x
  simp only [lacunary, mode_periodic _ x]

private theorem lacunary_norm {b : ℝ} (hb : 0 < b) (N : ℕ) (x : ℝ) :
    ‖lacunary b N x‖ ≤ ((1 - (4 : ℝ) ^ (-b))⁻¹) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mode_norm, mul_one,
    abs_of_nonneg (rpow_nonneg (frequency_pos _).le _)]
  exact geometric_bound hb _

private theorem lacunary_coefficient {N j : ℕ} (hj : j < N) (b : ℝ) :
    coefficient (lacunary b N) (frequency j) = ↑((frequency j : ℝ) ^ (-b)) := by
  simp only [coefficient, lacunary, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [mul_assoc, mode_mul, ← sub_eq_add_neg, integral_const_mul, mode_integral]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [sub_ne_zero.mpr (frequency_injective.ne hij)]
    · simp [hj]
  · intro i _
    exact on_unit_integrable ((continuous_const.mul (mode_continuous _)).mul (mode_continuous _))

private theorem geometric_threshold {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ k : ℕ, t * (frequency k : ℝ) ≤ 1 ∧ 1 < t * (frequency (k + 1) : ℝ) := by
  have h : ∃ k : ℕ, 1 < t * (frequency k : ℝ) := by
    have hpow : Tendsto (fun k : ℕ => t * (frequency k : ℝ)) atTop atTop := by
      simp only [frequency, Int.cast_pow, Int.cast_ofNat]
      exact Tendsto.const_mul_atTop ht (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact (hpow.eventually (eventually_gt_atTop (1 : ℝ))).exists
  have hn : Nat.find h ≠ 0 := by
    intro H
    have hh := Nat.find_spec h
    rw [H] at hh
    simp [frequency] at hh
    exact (not_lt_of_ge ht') hh
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hK : 1 < t * (frequency (Nat.find h) : ℝ) := Nat.find_spec h
  rw [hk] at hK
  refine ⟨k, le_of_not_gt ?_, hK⟩
  intro hh
  have hk' := Nat.find_min' h hh
  omega

private theorem sum_reindex_geometric {b : ℝ} (hb : 0 < b) (S : Finset ℕ) (e : ℕ → ℕ)
    (he : Set.InjOn e S) :
    ∑ j ∈ S, (frequency (e j) : ℝ) ^ (-b) ≤ ((1 - (4 : ℝ) ^ (-b))⁻¹) := by
  classical
  have H : (∑ j ∈ S.image e, (frequency j : ℝ) ^ (-b)) =
      ∑ j ∈ S, (frequency (e j) : ℝ) ^ (-b) := Finset.sum_image he
  rw [← H]
  exact geometric_bound hb _

private theorem lacunary_difference {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (N : ℕ) (x y : ℝ) (ht : 0 < |x - y|) (ht' : |x - y| ≤ 1) :
    ‖lacunary b N x - lacunary b N y‖ ≤
      (2 * π * ((1 - (4 : ℝ) ^ (-(1 - b)))⁻¹) +
        2 * ((1 - (4 : ℝ) ^ (-b))⁻¹)) * |x - y| ^ b := by
  classical
  let t := |x - y|
  obtain ⟨k, hk, hk'⟩ := geometric_threshold ht ht'
  let S := (Finset.range N).filter (fun j => j ≤ k)
  let T := (Finset.range N).filter (fun j => ¬ j ≤ k)
  let a (j : ℕ) : ℝ := (frequency j : ℝ) ^ (-b) *
    ‖mode (frequency j) x - mode (frequency j) y‖
  have hsum : ‖lacunary b N x - lacunary b N y‖ ≤ ∑ j ∈ Finset.range N, a j := by
    simp only [lacunary, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    simp [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (frequency_pos j).le _)]
  have hlo (j : ℕ) (hj : j ∈ S) :
      a j ≤ (2 * π * t ^ b) * (frequency (k - j) : ℝ) ^ (-(1 - b)) := by
    have hjk := (Finset.mem_filter.mp hj).2
    have hpj : 0 < (frequency j : ℝ) := frequency_pos j
    have hq : 0 < (frequency (k - j) : ℝ) := frequency_pos _
    have he : (frequency j : ℝ) * (frequency (k - j) : ℝ) = (frequency k : ℝ) := by
      rw [← frequency_add, Nat.add_sub_of_le hjk]
    have hle : t * (frequency j : ℝ) ≤ ((frequency (k - j) : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ hq, mul_assoc, he]
      exact hk
    calc
      a j ≤ (frequency j : ℝ) ^ (-b) * (2 * π * (frequency j : ℝ) * t) :=
        mul_le_mul_of_nonneg_left (mode_lipschitz j x y) (rpow_nonneg hpj.le _)
      _ = (2 * π * t ^ b) * (t * (frequency j : ℝ)) ^ (1 - b) := by
        have Ht : t ^ b * t ^ (1 - b) = t := by
          rw [← rpow_add (show 0 < t from ht), show b + (1 - b) = 1 by ring, rpow_one]
        have Hf : (frequency j : ℝ) ^ (1 - b) = (frequency j : ℝ) ^ (-b) * (frequency j : ℝ) := by
          rw [show 1 - b = -b + 1 by ring, rpow_add_one hpj.ne']
        rw [mul_rpow (show 0 ≤ t from ht.le) hpj.le, Hf]
        calc
          _ = (2 * π * ((frequency j : ℝ) ^ (-b) * (frequency j : ℝ))) *
              (t ^ b * t ^ (1 - b)) := by rw [Ht]; ring
          _ = _ := by ring
      _ ≤ _ := by
        rw [rpow_neg hq.le, ← inv_rpow hq.le]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hle
          (sub_nonneg.mpr hb'.le)) (by positivity)
  have hhi (j : ℕ) (hj : j ∈ T) :
      a j ≤ (2 * t ^ b) * (frequency (j - (k + 1)) : ℝ) ^ (-b) := by
    have hjk : k + 1 ≤ j := Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)
    have hq : 0 < (frequency (k + 1) : ℝ) := frequency_pos _
    have hr : 0 < (frequency (j - (k + 1)) : ℝ) := frequency_pos _
    have htK : (frequency (k + 1) : ℝ)⁻¹ ≤ t := by
      rw [← one_div, div_le_iff₀ hq]
      exact hk'.le
    have he : (frequency j : ℝ) = (frequency (k + 1) : ℝ) *
        (frequency (j - (k + 1)) : ℝ) := by
      rw [← frequency_add, Nat.add_sub_of_le hjk]
    have hnorm : ‖mode (frequency j) x - mode (frequency j) y‖ ≤ 2 := by
      simpa [mode_norm, one_add_one_eq_two] using
        norm_sub_le (mode (frequency j) x) (mode (frequency j) y)
    calc
      a j ≤ (frequency j : ℝ) ^ (-b) * 2 :=
        mul_le_mul_of_nonneg_left hnorm (rpow_nonneg (frequency_pos j).le _)
      _ = ((frequency (k + 1) : ℝ)⁻¹) ^ b *
          (frequency (j - (k + 1)) : ℝ) ^ (-b) * 2 := by
        rw [he, mul_rpow hq.le hr.le, inv_rpow hq.le, rpow_neg hq.le]
      _ ≤ _ := by
        have H := rpow_le_rpow (inv_nonneg.mpr hq.le) htK hb.le
        calc
          _ ≤ t ^ b * (frequency (j - (k + 1)) : ℝ) ^ (-b) * 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (rpow_nonneg hr.le _)) zero_le_two
          _ = _ := by ring
  have hsplit : ∑ j ∈ S, a j + ∑ j ∈ T, a j = ∑ j ∈ Finset.range N, a j :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hElo : ∑ j ∈ S, a j ≤ (2 * π * t ^ b) * ((1 - (4 : ℝ) ^ (-(1 - b)))⁻¹) := by
    calc
      _ ≤ ∑ j ∈ S, (2 * π * t ^ b) * (frequency (k - j) : ℝ) ^ (-(1 - b)) :=
        Finset.sum_le_sum hlo
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_reindex_geometric (sub_pos.mpr hb')
        intro i hi j hj h
        have h₁ := (Finset.mem_filter.mp hi).2
        have h₂ := (Finset.mem_filter.mp hj).2
        omega
  have hEhi : ∑ j ∈ T, a j ≤ (2 * t ^ b) * ((1 - (4 : ℝ) ^ (-b))⁻¹) := by
    calc
      _ ≤ ∑ j ∈ T, (2 * t ^ b) * (frequency (j - (k + 1)) : ℝ) ^ (-b) :=
        Finset.sum_le_sum hhi
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_reindex_geometric hb
        intro i hi j hj h
        have h₁ := (Finset.mem_filter.mp hi).2
        have h₂ := (Finset.mem_filter.mp hj).2
        change i - (k + 1) = j - (k + 1) at h
        omega
  rw [← hsplit] at hsum
  exact (hsum.trans (add_le_add hElo hEhi)).trans_eq (by dsimp [t]; ring)


private theorem embedding_fails_p_gt_one {p α : ℝ} (hp : 1 < p)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / p)
    (H : ∃ C > (0 : ℝ), ∀ (f : ℝ → ℂ) (M : ℝ), 0 ≤ M → HolderBound α f M →
      besovEnergy p f ≤ ENNReal.ofReal ((C * M) ^ p)) : False := by
  let b : ℝ := 1 / p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : 0 < b := one_div_pos.mpr hp0
  have hb' : b < 1 := (div_lt_iff₀ hp0).2 (by simpa using hp)
  have hα' : α < 1 := hα.trans_lt hb'
  have hfloor : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr hα'
  let A : ℝ := (1 - (4 : ℝ) ^ (-b))⁻¹
  let B : ℝ := (1 - (4 : ℝ) ^ (-(1 - b)))⁻¹
  have hA : 0 < A := inv_pos.mpr (sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb)))
  have hB : 0 < B := inv_pos.mpr (sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (sub_pos.mpr hb'))))
  let M := 2 * π * B + 2 * A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hAM : A ≤ M := by dsimp [M]; nlinarith [mul_nonneg pi_pos.le hB.le]
  have hh (N : ℕ) : HolderBound α (lacunary b N) M := by
    refine ⟨lacunary_periodic _ _, ?_⟩
    rw [hfloor]
    refine ⟨contDiff_zero.2 (lacunary_continuous _ _), ?_, ?_⟩
    · intro k hk x
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      simpa [hk0] using (lacunary_norm hb N x).trans hAM
    · intro hpos x y
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero]
      by_cases hxy : x = y
      · subst y
        simpa using mul_nonneg hM (rpow_nonneg (abs_nonneg (x - x)) α)
      · have hpos' : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
        by_cases ht : |x - y| ≤ 1
        · exact (lacunary_difference hb hb' N x y hpos' ht).trans
            (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hpos' ht hα) hM)
        · have hr : 1 ≤ |x - y| ^ α := one_le_rpow (le_of_not_ge ht) hα0
          have hnorm := norm_sub_le (lacunary b N x) (lacunary b N y)
          exact hnorm.trans ((add_le_add (lacunary_norm hb N x) (lacunary_norm hb N y)).trans
            ((by dsimp [M]; nlinarith [mul_nonneg pi_pos.le hB.le] : A + A ≤ M).trans
              (by simpa using mul_le_mul_of_nonneg_left hr hM)))
  obtain ⟨C, hC, hEmbed⟩ := H
  obtain ⟨N, hN⟩ := exists_nat_gt ((C * M) ^ p)
  have hsum := sum_coefficients_lower hp.le (lacunary_continuous b N) (lacunary_periodic b N) N
  have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
      (frequency j : ℝ) * ‖coefficient (lacunary b N) (frequency j)‖ ^ p = 1 := by
    rw [lacunary_coefficient (Finset.mem_range.mp hj), Complex.norm_real, norm_eq_abs,
      abs_of_nonneg (rpow_nonneg (frequency_pos j).le _), ← rpow_mul (frequency_pos j).le,
      show -b * p = -1 by dsimp [b]; field_simp, rpow_neg_one]
    exact mul_inv_cancel₀ (frequency_pos j).ne'
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have contradiction := (ENNReal.ofReal_le_ofReal_iff (rpow_nonneg (mul_nonneg hC.le hM) _)).mp
    (hsum.trans (hEmbed _ M hM (hh N)))
  exact hN.not_ge contradiction


open scoped ComplexConjugate

private theorem mode_conj (m : ℤ) (x : ℝ) : conj (mode m x) = mode (-m) x := by
  rw [mode, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mode]
  congr 1
  push_cast
  ring

private theorem mode_square_integral {ι : Type*} (S : Finset ι) (w : ι → ℤ) :
    (∫ x, ‖∑ i ∈ S, mode (w i) x‖ ^ 2 ∂unitMeasure) =
      ∑ i ∈ S, ∑ j ∈ S, if w i = w j then (1 : ℝ) else 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_sum]
  have hEq (x : ℝ) : ((‖∑ i ∈ S, mode (w i) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, mode (w i - w j) x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mode_conj, mode_mul, sub_eq_add_neg]
  simp_rw [hEq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [mode_integral]
      simp [sub_eq_zero, apply_ite Complex.ofReal]
    · intro j _
      exact on_unit_integrable (mode_continuous _)
  · intro i _
    exact on_unit_integrable (continuous_finsetSum _ fun _ _ => mode_continuous _)

private theorem frequency_pair_rigid {i j k l : ℕ}
    (h : frequency i + frequency j = frequency k + frequency l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have aux {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
      (he : (frequency a : ℝ) + frequency b = (frequency c : ℝ) + frequency d) :
      a = c ∧ b = d := by
    have hstep (u : ℕ) : (frequency (u + 1) : ℝ) = 4 * (frequency u : ℝ) := by
      rw [frequency_add]
      norm_num [frequency]
      all_goals ring
    have H {v u w : ℕ} (hv : u ≤ v) (hw : v < w) :
        (frequency u : ℝ) + frequency v < (frequency w : ℝ) := by
      have hv' := frequency_mono.monotone hv
      have hw' := frequency_mono.monotone (Nat.succ_le_iff.mpr hw)
      rw [hstep] at hw'
      linarith [frequency_pos v]
    have hv : b = d := by
      by_contra! hd
      rcases lt_or_gt_of_ne hd with hbd | hdb
      · linarith [H hab hbd, frequency_pos c]
      · linarith [H hcd hdb, frequency_pos a]
    subst d
    exact ⟨frequency_mono.injective (add_right_cancel he), rfl⟩
  have he : (frequency i : ℝ) + frequency j = (frequency k : ℝ) + frequency l := by
    exact_mod_cast h
  rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
  · exact Or.inl (aux hij hkl he)
  · exact Or.inr (aux hij hlk (by simpa only [add_comm (frequency l : ℝ)] using he))
  · exact Or.inr (And.symm (aux hji hkl (by simpa only [add_comm (frequency j : ℝ)] using he)))
  · exact Or.inl (And.symm (aux hji hlk
      (by simpa only [add_comm (frequency j : ℝ), add_comm (frequency l : ℝ)] using he)))

private noncomputable def probe (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, mode (-frequency j) x

private theorem probe_continuous (N : ℕ) : Continuous (probe N) :=
  continuous_finsetSum _ fun _ _ => mode_continuous _

private theorem probe_periodic (N : ℕ) : Periodic (probe N) 1 := by
  intro x
  simp only [probe, mode_periodic _ x]

private theorem probe_second (N : ℕ) :
    (∫ x, ‖probe N x‖ ^ 2 ∂unitMeasure) = (N : ℝ) := by
  simp only [probe]
  rw [mode_square_integral]
  have hval (i : ℕ) (hi : i ∈ Finset.range N) :
      (∑ j ∈ Finset.range N, if -frequency i = -frequency j then (1 : ℝ) else 0) = 1 := by
    simp [frequency_injective.eq_iff, hi]
  rw [Finset.sum_congr rfl hval]
  simp

private theorem probe_fourth (N : ℕ) :
    (∫ x, ‖probe N x‖ ^ 4 ∂unitMeasure) ≤ 2 * (N : ℝ) ^ 2 := by
  classical
  let J := Finset.range N ×ˢ Finset.range N
  let w (i : ℕ × ℕ) : ℤ := -frequency i.1 - frequency i.2
  have hpoint (x : ℝ) : (probe N x) ^ 2 = ∑ i ∈ J, mode (w i) x := by
    rw [pow_two, probe]
    dsimp only [J]
    rw [Finset.sum_product, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mode_mul, w, sub_eq_add_neg]
  have he : (∫ x, ‖probe N x‖ ^ 4 ∂unitMeasure) =
      ∫ x, ‖∑ i ∈ J, mode (w i) x‖ ^ 2 ∂unitMeasure := by
    apply integral_congr_ae
    filter_upwards with x
    rw [← hpoint, norm_pow, ← pow_mul]
  rw [he, mode_square_integral]
  have hterm (i : ℕ × ℕ) (hi : i ∈ J) :
      (∑ j ∈ J, if w i = w j then (1 : ℝ) else 0) ≤ 2 := by
    calc
      _ ≤ ∑ j ∈ J, ((if j = i then (1 : ℝ) else 0) +
          (if j = i.swap then (1 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro j hj
        split
        · rename_i h
          have hr := frequency_pair_rigid (i := i.1) (j := i.2) (k := j.1) (l := j.2)
            (by dsimp [w] at h; linarith)
          rcases hr with ⟨H₁, H₂⟩ | ⟨H₁, H₂⟩
          · have heq : j = i := Prod.ext H₁.symm H₂.symm
            simp [heq]
            split <;> norm_num
          · have heq : j = i.swap := Prod.ext H₂.symm H₁.symm
            simp [heq]
            split <;> norm_num
        · split <;> split <;> norm_num
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', hi, if_true]
        split <;> norm_num
  calc
    _ ≤ ∑ _ ∈ J, (2 : ℝ) := Finset.sum_le_sum hterm
    _ = _ := by simp [J, Finset.card_product, Nat.cast_mul, pow_two]; ring

private theorem cauchy_squared {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x ∂unitMeasure) ^ 2 ≤
      (∫ x, f x ^ 2 ∂unitMeasure) * (∫ x, g x ^ 2 ∂unitMeasure) := by
  have hF := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (on_unit_integrable (hf.pow 2))
  have hG := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (on_unit_integrable (hg.pow 2))
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (ae_of_all _ hf0) (ae_of_all _ hg0)
    (by simpa using hF) (by simpa using hG)
  have hI : 0 ≤ ∫ x, f x * g x ∂unitMeasure := integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x)
  have hI₁ : 0 ≤ ∫ x, f x ^ 2 ∂unitMeasure := integral_nonneg fun _ => sq_nonneg _
  have hI₂ : 0 ≤ ∫ x, g x ^ 2 ∂unitMeasure := integral_nonneg fun _ => sq_nonneg _
  simp only [rpow_two, ← sqrt_eq_rpow] at H
  have H' := pow_le_pow_left₀ hI H 2
  rwa [mul_pow, sq_sqrt hI₁, sq_sqrt hI₂] at H'

private theorem probe_large {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ≤ 2 * (∫ x, ‖probe N x‖ ∂unitMeasure) ^ 2 := by
  let a : ℝ → ℝ := fun x => ‖probe N x‖
  have ha : Continuous a := (probe_continuous N).norm
  have ha0 (x : ℝ) : 0 ≤ a x := norm_nonneg _
  have hs : Continuous (fun x => sqrt (a x)) := continuous_sqrt.comp ha
  have hsP : Continuous (fun x => sqrt (a x) * a x) := hs.mul ha
  have h₁ := cauchy_squared hs hsP (fun _ => sqrt_nonneg _)
    (fun x => mul_nonneg (sqrt_nonneg _) (ha0 x))
  have h₂ := cauchy_squared ha (ha.pow 2) ha0 (fun _ => sq_nonneg _)
  have he₁ (x : ℝ) : sqrt (a x) * (sqrt (a x) * a x) = a x ^ 2 := by
    rw [← mul_assoc, ← pow_two, sq_sqrt (ha0 x), pow_two]
  have he₂ (x : ℝ) : (sqrt (a x) * a x) ^ 2 = a x * (a x) ^ 2 := by
    rw [mul_pow, sq_sqrt (ha0 x)]
  simp_rw [he₁, sq_sqrt (ha0 _), he₂] at h₁
  have hA : 0 ≤ ∫ x, a x ∂unitMeasure := integral_nonneg ha0
  have hB : 0 ≤ ∫ x, a x * a x ^ 2 ∂unitMeasure :=
    integral_nonneg fun x => mul_nonneg (ha0 x) (sq_nonneg _)
  have hNorm : (∫ x, a x ^ 2 ∂unitMeasure) = (N : ℝ) := probe_second N
  have hFourth : (∫ x, (a x ^ 2) ^ 2 ∂unitMeasure) ≤ 2 * (N : ℝ) ^ 2 := by
    simpa only [← pow_mul] using probe_fourth N
  rw [hNorm] at h₁ h₂
  have hs₁ := pow_le_pow_left₀ (sq_nonneg (N : ℝ)) h₁ 2
  rw [mul_pow] at hs₁
  have hs₂ := mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left hFourth (Nat.cast_nonneg N))) (sq_nonneg (∫ x, a x ∂unitMeasure))
  have hh := hs₁.trans hs₂
  have hpos : 0 < (N : ℝ) ^ 3 := by exact pow_pos (Nat.cast_pos.mpr hN) _
  apply (mul_le_mul_iff_left₀ hpos).mp
  convert hh using 1 <;> ring


private theorem coefficient_derivative {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (m : ℤ) :
    coefficient (deriv f) m = (↑(2 * π * (m : ℝ)) * Complex.I) * coefficient f m := by
  let c : ℂ := ↑(2 * π * (m : ℝ)) * Complex.I
  let F : ℝ → ℂ := fun x => f x * mode (-m) x
  have hD (x : ℝ) : HasDerivAt F
      (deriv f x * mode (-m) x - c * (f x * mode (-m) x)) x := by
    have H := ((hf.differentiable one_ne_zero x).hasDerivAt).mul (mode_derivative (-m) x)
    have he : deriv f x * mode (-m) x +
        f x * (↑(2 * π * ((-m : ℤ) : ℝ)) * Complex.I * mode (-m) x) =
        deriv f x * mode (-m) x - c * (f x * mode (-m) x) := by
      dsimp [c]
      push_cast
      ring
    rw [he] at H
    exact H
  have hdc : Continuous (deriv f) := (contDiff_one_iff_deriv.1 hf).2
  have h1 : Continuous (fun x => deriv f x * mode (-m) x) := hdc.mul (mode_continuous _)
  have h2 : Continuous (fun x => c * (f x * mode (-m) x)) :=
    continuous_const.mul (hf.continuous.mul (mode_continuous _))
  have hc₀ : Continuous (fun x => deriv f x * mode (-m) x - c * (f x * mode (-m) x)) :=
    h1.sub h2
  have H := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1)
    F (funext fun x => (hD x).deriv) (fun x _ => (hD x).differentiableAt)
    hc₀.continuousOn
  have hP : F 1 = F 0 := by
    have h := hp 0
    have hh := mode_periodic (-m) 0
    simp only [zero_add] at h hh
    simp only [F, h, hh]
  rw [hP, sub_self, intervalIntegral.integral_of_le zero_le_one] at H
  change (∫ x, deriv f x * mode (-m) x - c * (f x * mode (-m) x) ∂unitMeasure) = 0 at H
  rw [integral_sub (on_unit_integrable h1) (on_unit_integrable h2), integral_const_mul] at H
  exact sub_eq_zero.mp H

private theorem unit_primitive {g : ℝ → ℂ} (hg : Continuous g) (hp : Periodic g 1)
    (hmean : (∫ x, g x ∂unitMeasure) = 0) (hgb : ∀ x, ‖g x‖ ≤ 2) :
    ∃ f : ℝ → ℂ, Periodic f 1 ∧ ContDiff ℝ 1 f ∧ deriv f = g ∧ ∀ x, ‖f x‖ ≤ 2 := by
  let f : ℝ → ℂ := fun x => ∫ t in 0..x, g t
  have hD (x : ℝ) : HasDerivAt f (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hderiv : deriv f = g := funext fun x => (hD x).deriv
  have hf : ContDiff ℝ 1 f := contDiff_one_iff_deriv.2
    ⟨fun x => (hD x).differentiableAt, hderiv.symm ▸ hg⟩
  have hP : Periodic f 1 := by
    intro x
    have h := hp.intervalIntegral_add_eq x 0
    rw [zero_add, intervalIntegral.integral_of_le zero_le_one] at h
    change (∫ t in x..x + 1, g t) = ∫ t, g t ∂unitMeasure at h
    rw [hmean] at h
    dsimp [f]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 x)
      (hg.intervalIntegrable x (x + 1)), h, add_zero]
  refine ⟨f, hP, hf, hderiv, fun x => ?_⟩
  let t := Int.fract x
  have ht : 0 ≤ t := Int.fract_nonneg x
  have ht' : t ≤ 1 := (Int.fract_lt_one x).le
  have hX : f x = f t := by
    have h := hP.zsmul ⌊x⌋ t
    rw [zsmul_eq_mul, mul_one] at h
    simpa [t, Int.fract_add_floor] using h
  rw [hX]
  change ‖∫ u in 0..t, g u‖ ≤ 2
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (fun y _ => hgb y)
  simp only [sub_zero, abs_of_nonneg ht] at H
  exact H.trans (by linarith)

private theorem cOne_holder {α : ℝ} {f : ℝ → ℂ} (hα0 : 0 ≤ α) (hα : α ≤ 1)
    (hf : ContDiff ℝ 1 f) (hp : Periodic f 1)
    (hfb : ∀ x, ‖f x‖ ≤ 2) (hdb : ∀ x, ‖deriv f x‖ ≤ 2) :
    HolderBound α f 4 := by
  have hfloor : ⌊α⌋₊ ≤ 1 := by
    exact_mod_cast (Nat.floor_le hα0).trans hα
  refine ⟨hp, hf.of_le (by exact_mod_cast hfloor), ?_, ?_⟩
  · intro k hk x
    have hk' : k ≤ 1 := hk.trans hfloor
    interval_cases k
    · simpa using (hfb x).trans (by norm_num : (2 : ℝ) ≤ 4)
    · simpa using (hdb x).trans (by norm_num : (2 : ℝ) ≤ 4)
  · intro hpos x y
    have hα' : α < 1 := by
      refine lt_of_le_of_ne hα fun he => ?_
      subst α
      norm_num at hpos
    have hflo : ⌊α⌋₊ = 0 := Nat.floor_eq_zero.mpr hα'
    simp only [hflo, iteratedDeriv_zero, Nat.cast_zero, sub_zero]
    by_cases hxy : x = y
    · subst y
      simpa using (show 0 ≤ 4 * |x - x| ^ α by positivity)
    · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      by_cases hb : |x - y| ≤ 1
      · have hL := convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hdb z)
          (mem_univ y) (mem_univ x)
        have hr : |x - y| ≤ |x - y| ^ α := by
          conv_lhs => rw [← rpow_one |x - y|]
          exact rpow_le_rpow_of_exponent_ge hd hb hα
        exact hL.trans (by rw [Real.norm_eq_abs]; nlinarith [rpow_nonneg hd.le α])
      · have hr : 1 ≤ |x - y| ^ α := one_le_rpow (le_of_not_ge hb) hα0
        exact (norm_sub_le _ _).trans (by linarith [hfb x, hfb y])

private noncomputable def probeTest (N : ℕ) (x : ℝ) : ℂ :=
  conj (probe N x) / ↑(1 + ‖probe N x‖)

private theorem test_continuous (N : ℕ) : Continuous (probeTest N) :=
  (Complex.continuous_conj.comp (probe_continuous N)).div
    (Complex.continuous_ofReal.comp (continuous_const.add (probe_continuous N).norm))
    (fun _ => Complex.ofReal_ne_zero.mpr (by positivity))

private theorem test_periodic (N : ℕ) : Periodic (probeTest N) 1 := by
  intro x
  simp only [probeTest, probe_periodic N x]

private theorem test_norm (N : ℕ) (x : ℝ) : ‖probeTest N x‖ ≤ 1 := by
  unfold probeTest
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

private theorem probe_test_bound (N : ℕ) :
    (∫ x, ‖probe N x‖ ∂unitMeasure) ≤
      1 + ∑ j ∈ Finset.range N, ‖coefficient (probeTest N) (frequency j)‖ := by
  let Q (x : ℝ) := ‖probe N x‖ ^ 2 / (1 + ‖probe N x‖)
  have hQ : Continuous Q := ((probe_continuous N).norm.pow 2).div
    (continuous_const.add (probe_continuous N).norm) (fun x => by positivity)
  have hQa : 0 ≤ ∫ x, Q x ∂unitMeasure := integral_nonneg fun x => div_nonneg (sq_nonneg _) (by positivity)
  have hrep (x : ℝ) : probeTest N x * probe N x = (Q x : ℂ) := by
    unfold probeTest
    rw [div_mul_eq_mul_div, mul_comm (conj (probe N x)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp [Q]
    push_cast
    rfl
  have hM : (∫ x, probeTest N x * probe N x ∂unitMeasure) =
      ↑(∫ x, Q x ∂unitMeasure) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ hrep)
  have hE : (∫ x, probeTest N x * probe N x ∂unitMeasure) =
      ∑ j ∈ Finset.range N, coefficient (probeTest N) (frequency j) := by
    simp only [probe, Finset.mul_sum, coefficient]
    rw [integral_finsetSum]
    intro j _
    exact on_unit_integrable ((test_continuous N).mul (mode_continuous _))
  have hS : (∫ x, ‖probe N x‖ ∂unitMeasure) - 1 ≤ ∫ x, Q x ∂unitMeasure := by
    have H := integral_mono (on_unit_integrable ((probe_continuous N).norm.sub continuous_const))
      (on_unit_integrable hQ) (fun x => show ‖probe N x‖ - 1 ≤ Q x by
        apply (le_div_iff₀ (by positivity : 0 < 1 + ‖probe N x‖)).2
        nlinarith)
    simpa [integral_sub (on_unit_integrable (probe_continuous N).norm) (integrable_const (1 : ℝ))]
      using H
  have hN := norm_sum_le (Finset.range N) (fun j => coefficient (probeTest N) (frequency j))
  rw [← hE, hM, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQa] at hN
  linarith

private theorem embedding_fails_p_one {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1)
    (H : ∃ C > (0 : ℝ), ∀ (f : ℝ → ℂ) (M : ℝ), 0 ≤ M → HolderBound α f M →
      besovEnergy 1 f ≤ ENNReal.ofReal ((C * M) ^ (1 : ℝ))) : False := by
  obtain ⟨C, hC, hEmbed⟩ := H
  let D : ℝ := 1 + 2 * π * (C * 4)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨N, hND⟩ := exists_nat_gt (2 * D ^ 2)
  have hN : 0 < N := Nat.cast_pos.mp ((by positivity : 0 < 2 * D ^ 2).trans hND)
  let g₀ := probeTest N
  let mean := ∫ x, g₀ x ∂unitMeasure
  let g : ℝ → ℂ := fun x => g₀ x - mean
  have hg : Continuous g := (test_continuous N).sub continuous_const
  have hPg : Periodic g 1 := fun x => by dsimp [g, g₀]; rw [test_periodic N x]
  have hm : ‖mean‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := unitMeasure) (ae_of_all _ (test_norm N))
  have hb (x : ℝ) : ‖g x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [test_norm N x])
  have hmean : (∫ x, g x ∂unitMeasure) = 0 := by
    change (∫ x, g₀ x - mean ∂unitMeasure) = 0
    rw [integral_sub (on_unit_integrable (test_continuous N)) (integrable_const mean)]
    simp only [integral_const, probReal_univ, one_smul]
    change (∫ x, g₀ x ∂unitMeasure) - (∫ x, g₀ x ∂unitMeasure) = 0
    exact sub_self _
  obtain ⟨f, hpf, hcf, hfD, hfb⟩ := unit_primitive hg hPg hmean hb
  have hdf (x : ℝ) : ‖deriv f x‖ ≤ 2 := hfD ▸ hb x
  have hbound : HolderBound α f 4 := cOne_holder hα0 hα hcf hpf hfb hdf
  have hB := (sum_coefficients_lower (le_rfl : (1 : ℝ) ≤ 1) hcf.continuous hpf N).trans
    (hEmbed f 4 (by norm_num) hbound)
  simp only [rpow_one] at hB
  have hR := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * 4)).mp hB
  have hcoef (j : ℕ) : coefficient g₀ (frequency j) = coefficient g (frequency j) := by
    have hm0 : -frequency j ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mp (frequency_pos j).ne')
    rw [show g = fun x => g₀ x - mean from rfl,
      coefficient_sub (test_continuous N) continuous_const]
    simp [g₀, coefficient, integral_const_mul, mode_integral, hm0]
  have hcoef' (j : ℕ) : ‖coefficient g₀ (frequency j)‖ =
      (2 * π) * ((frequency j : ℝ) * ‖coefficient f (frequency j)‖) := by
    rw [hcoef, ← hfD, coefficient_derivative hcf hpf, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity [frequency_pos j])]
    ring
  have hL : (∫ x, ‖probe N x‖ ∂unitMeasure) ≤ D := by
    apply (probe_test_bound N).trans
    change 1 + ∑ j ∈ Finset.range N, ‖coefficient g₀ (frequency j)‖ ≤ D
    simp_rw [hcoef']
    rw [← Finset.mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hR (mul_nonneg zero_le_two pi_pos.le)) 1
  have hL0 : 0 ≤ ∫ x, ‖probe N x‖ ∂unitMeasure := integral_nonneg fun _ => norm_nonneg _
  exact hND.not_ge ((probe_large hN).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL 2) zero_le_two))

end OMA.Mo254149

open OMA.Mo254149 in
theorem OMA.solution : type_of% @OMA.S_mo_254149.main := by
  intro p α hp hα
  constructor
  · intro H
    by_contra! h
    rcases hp.eq_or_lt with q | q
    · subst p
      exact embedding_fails_p_one hα (by simpa using h) H
    · exact embedding_fails_p_gt_one q hα h H
  · exact upper hp

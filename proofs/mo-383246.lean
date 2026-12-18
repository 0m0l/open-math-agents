import OMAStatements.S_mo_383246

open OMA.S_mo_383246
open Set MeasureTheory Real

namespace OMA.P_mo_383246

theorem density (R x y : ℝ) (hR : 0 < R) (h : 0 < R^2-x^2-y^2) :
    areaDensity R x y = R / (Real.sqrt (R^2-x^2-y^2))^3 := by
  let d := Real.sqrt (R^2-x^2-y^2)
  have hd : 0 < d := Real.sqrt_pos.2 h
  have hd2 : d^2 = R^2-x^2-y^2 := Real.sq_sqrt h.le
  have hx : HasDerivAt (fun s : ℝ => R^2-s^2-y^2) (-2*x) x := by
    convert (((hasDerivAt_pow 2 x).const_sub (R^2)).sub_const (y^2)) using 1 <;> first | rfl | (ext z; rfl) | (norm_num <;> ring)
  have hy : HasDerivAt (fun s : ℝ => R^2-x^2-s^2) (-2*y) y := by
    convert ((hasDerivAt_pow 2 y).const_sub (R^2-x^2)) using 1 <;> first | rfl | (ext z; rfl) | (norm_num <;> ring)
  have hx' := (hx.sqrt h.ne').deriv
  have hy' := (hy.sqrt h.ne').deriv
  change deriv (fun s => hemi R s y) x = (-2*x)/(2*d) at hx'
  change deriv (fun s => hemi R x s) y = (-2*y)/(2*d) at hy'
  have hx'' : deriv (fun s => hemi R s y) x = -x/d := by
    rw [hx']; ring
  have hy'' : deriv (fun s => hemi R x s) y = -y/d := by
    rw [hy']; ring
  unfold areaDensity
  rw [hx'', hy'']
  change Real.sqrt (1+(-x/d)^2+(-y/d)^2)/d^2 = R/d^3
  have hsq : 1+(-x/d)^2+(-y/d)^2 = (R/d)^2 := by
    field_simp
    nlinarith [hd2]
  rw [hsq, Real.sqrt_sq (div_nonneg hR.le hd.le)]
  field_simp

theorem radial (R e b : ℝ) (hR : 0 < R) (he : 0 < e) (hb : 0 ≤ b)
    (hb2 : b^2 = R^2-e^2) :
    (∫ t in Ioo 0 b, t * (R / (Real.sqrt (R^2-t^2))^3)) = R/e-1 := by
  let F : ℝ → ℝ := fun t => R / Real.sqrt (R^2-t^2)
  let g : ℝ → ℝ := fun t => t * (R / (Real.sqrt (R^2-t^2))^3)
  have hpos : ∀ t ∈ Icc 0 b, 0 < R^2-t^2 := by
    intro t ht
    have hn : 0 ≤ (b-t)*(b+t) := mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg hb ht.1)
    nlinarith [sq_pos_of_pos he]
  have hder : ∀ t ∈ Icc 0 b, HasDerivAt F (g t) t := by
    intro t ht
    have hp := hpos t ht
    have hpoly : HasDerivAt (fun s : ℝ => R^2-s^2) (-2*t) t := by
      convert ((hasDerivAt_pow 2 t).const_sub (R^2)) using 1 <;> first | rfl | (ext z; rfl) | (norm_num <;> ring)
    have hs := hpoly.sqrt hp.ne'
    have hne : Real.sqrt (R^2-t^2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hquot := (hasDerivAt_const t R).div hs hne
    convert hquot using 1 <;> first | rfl | (ext z; rfl) | (dsimp [g]; field_simp; ring)
  have hcont : ContinuousOn g (Icc 0 b) := by
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (hpos t ht)).ne'
  have hFTC : (∫ t in (0:ℝ)..b, g t) = F b-F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rwa [uIcc_of_le hb]
    · exact hcont.intervalIntegrable_of_Icc hb
  change (∫ t in Ioo 0 b, g t) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb, hFTC]
  have hb' : R^2-b^2 = e^2 := by linarith
  simp [F, hb', Real.sqrt_sq he.le, Real.sqrt_sq hR.le, hR.ne']

end OMA.P_mo_383246

open OMA.P_mo_383246

theorem OMA.solution : type_of% @OMA.S_mo_383246.main := by
  intro R e hR he her
  have hpos : 0 < R^2-e^2 := by
    nlinarith [mul_pos (sub_pos.mpr her) (add_pos hR he)]
  let b := Real.sqrt (R^2-e^2)
  have hb : 0 < b := Real.sqrt_pos.mpr hpos
  have hb2 : b^2 = R^2-e^2 := Real.sq_sqrt hpos.le
  let D : Set (ℝ × ℝ) := {p | p.1^2+p.2^2 < R^2-e^2}
  let T : Set (ℝ × ℝ) := Ioo 0 b ×ˢ Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ := fun p => areaDensity R p.1 p.2
  let g : ℝ × ℝ → ℝ := fun p => p.1 * (R / (Real.sqrt (R^2-p.1^2))^3)
  have hD : MeasurableSet D := by
    apply (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hT : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
  change (∫ p in D, f p) = _
  rw [← integral_indicator hD, ← integral_comp_polarCoord_symm]
  have hcongr : (∫ p in polarCoord.target, p.1 • D.indicator f (polarCoord.symm p)) =
      ∫ p in polarCoord.target, T.indicator g p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hsum : (p.1*cos p.2)^2+(p.1*sin p.2)^2 = p.1^2 := by
      calc
        _ = p.1^2*(cos p.2^2+sin p.2^2) := by ring
        _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
    have hmem : polarCoord.symm p ∈ D ↔ p ∈ T := by
      change (p.1*cos p.2)^2+(p.1*sin p.2)^2 < R^2-e^2 ↔
        p.1 ∈ Ioo 0 b ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
      rw [hsum, ← hb2]
      simp only [mem_Ioo]
      constructor
      · intro h
        refine ⟨⟨hr, ?_⟩, hp.2⟩
        by_contra! hn
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hr.le hb.le)]
      · rintro ⟨⟨_, h⟩, _⟩
        nlinarith [mul_pos (sub_pos.mpr h) (add_pos hr hb)]
    change p.1 • D.indicator f (polarCoord.symm p) = T.indicator g p
    by_cases h : polarCoord.symm p ∈ D
    · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
      have hxy : 0 < R^2-(p.1*cos p.2)^2-(p.1*sin p.2)^2 := by
        change (p.1*cos p.2)^2+(p.1*sin p.2)^2 < R^2-e^2 at h
        nlinarith [sq_pos_of_pos he]
      change p.1 * areaDensity R (p.1*cos p.2) (p.1*sin p.2) = g p
      rw [density R _ _ hR hxy]
      have hf : R^2-(p.1*cos p.2)^2-(p.1*sin p.2)^2 = R^2-p.1^2 := by linarith
      rw [hf]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun ht => h (hmem.mpr ht)), smul_zero]
  rw [hcongr, setIntegral_indicator hT]
  have hsub : T ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1.1, hp.2⟩
  rw [inter_eq_right.mpr hsub]
  change (∫ p in Ioo 0 b ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 * (R / (Real.sqrt (R^2-p.1^2))^3)) = _
  have hprod : (∫ p in Ioo 0 b ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 * (R / (Real.sqrt (R^2-p.1^2))^3)) =
      (∫ t in Ioo 0 b, t * (R / (Real.sqrt (R^2-t^2))^3)) *
        ∫ θ in Ioo (-Real.pi) Real.pi, (1:ℝ) := by
    change (∫ p in Ioo 0 b ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 * (R / (Real.sqrt (R^2-p.1^2))^3) ∂(volume.prod volume)) = _
    simpa only [mul_one] using (setIntegral_prod_mul
      (fun t : ℝ => t * (R / (Real.sqrt (R^2-t^2))^3))
      (fun _ : ℝ => (1:ℝ)) (Ioo 0 b) (Ioo (-Real.pi) Real.pi))
  rw [hprod, radial R e b hR he hb.le hb2]
  rw [setIntegral_const, volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  simp only [smul_eq_mul, mul_one]
  ring

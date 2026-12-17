import OMAStatements.S_mo_449875
import Mathlib

open MeasureTheory Set Filter

private theorem mo449875_p_Iic {x : ℝ} (hx : x ≤ 0) :
    OMA.S_mo_449875.p x = (1 / 2 : ℝ) * Real.exp x := by
  simp [OMA.S_mo_449875.p, abs_of_nonpos hx]

private theorem mo449875_p_Ici {x : ℝ} (hx : 0 ≤ x) :
    OMA.S_mo_449875.p x = (1 / 2 : ℝ) * Real.exp (-x) := by
  simp [OMA.S_mo_449875.p, abs_of_nonneg hx]

private theorem mo449875_integral : ∫ x, OMA.S_mo_449875.p x ∂volume = 1 := by
  have hneg_eq : EqOn (fun x : ℝ => (1 / 2 : ℝ) * Real.exp x) OMA.S_mo_449875.p (Iic 0) :=
    fun x hx => (mo449875_p_Iic (mem_Iic.mp hx)).symm
  have hpos_eq : EqOn (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-x)) OMA.S_mo_449875.p (Ioi 0) :=
    fun x hx => (mo449875_p_Ici (le_of_lt (mem_Ioi.mp hx))).symm
  have hi1 : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * Real.exp x) (Iic 0) volume :=
    (integrableOn_exp_Iic 0).const_mul _
  have hi2 : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-x)) (Ioi 0) volume :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have hI1 : IntegrableOn OMA.S_mo_449875.p (Iic 0) volume :=
    hi1.congr_fun hneg_eq measurableSet_Iic
  have hI2 : IntegrableOn OMA.S_mo_449875.p (Ioi 0) volume :=
    hi2.congr_fun hpos_eq measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi hI1 hI2,
    ← setIntegral_congr_fun measurableSet_Iic hneg_eq,
    ← setIntegral_congr_fun measurableSet_Ioi hpos_eq,
    integral_const_mul, integral_const_mul, integral_exp_Iic_zero, integral_exp_neg_Ioi_zero]
  norm_num

private theorem mo449875_not_diff : ¬ DifferentiableAt ℝ OMA.S_mo_449875.p 0 := by
  intro hdiff
  have hqp : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-x)) (-(1 / 2 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.const_mul (1 / 2 : ℝ))
  have hqm : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.exp x) (1 / 2 : ℝ) 0 := by
    simpa using ((Real.hasDerivAt_exp (0 : ℝ)).const_mul (1 / 2 : ℝ))
  have hright : HasDerivWithinAt OMA.S_mo_449875.p (-(1 / 2 : ℝ)) (Ici 0) 0 :=
    hqp.hasDerivWithinAt.congr (fun x hx => mo449875_p_Ici (mem_Ici.mp hx))
      (mo449875_p_Ici le_rfl)
  have hleft : HasDerivWithinAt OMA.S_mo_449875.p (1 / 2 : ℝ) (Iic 0) 0 :=
    hqm.hasDerivWithinAt.congr (fun x hx => mo449875_p_Iic (mem_Iic.mp hx))
      (mo449875_p_Iic le_rfl)
  have hr : deriv OMA.S_mo_449875.p 0 = -(1 / 2 : ℝ) :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hright
  have hl : deriv OMA.S_mo_449875.p 0 = (1 / 2 : ℝ) :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hleft
  linarith

private theorem mo449875_right (q r : ℝ → ℝ) (hq : ∀ x, HasDerivAt q (r x) x)
    (hqc : Continuous q) (hrc : Continuous r) (hqs : HasCompactSupport q) :
    IntegrableOn (fun x : ℝ => (r x - q x) * ((1 / 4 : ℝ) * Real.exp (-x))) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (r x - q x) * ((1 / 4 : ℝ) * Real.exp (-x)) ∂volume =
        -(q 0 * (1 / 4 : ℝ)) := by
  have hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ => q y * ((1 / 4 : ℝ) * Real.exp (-y)))
      ((r x - q x) * ((1 / 4 : ℝ) * Real.exp (-x))) x := fun x =>
    ((hq x).mul (((hasDerivAt_neg' x).exp).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
  have hFs : HasCompactSupport (fun y : ℝ => q y * ((1 / 4 : ℝ) * Real.exp (-y))) :=
    hqs.mul_right
  have hd : deriv (fun y : ℝ => q y * ((1 / 4 : ℝ) * Real.exp (-y))) =
      fun x : ℝ => (r x - q x) * ((1 / 4 : ℝ) * Real.exp (-x)) :=
    funext fun x => (hF x).deriv
  have hGs : HasCompactSupport
      (fun x : ℝ => (r x - q x) * ((1 / 4 : ℝ) * Real.exp (-x))) := by
    have h := hFs.deriv
    rwa [hd] at h
  have hGc : Continuous (fun x : ℝ => (r x - q x) * ((1 / 4 : ℝ) * Real.exp (-x))) :=
    (hrc.sub hqc).mul (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hGi : IntegrableOn (fun x : ℝ => (r x - q x) * ((1 / 4 : ℝ) * Real.exp (-x)))
      (Ioi 0) volume := (hGc.integrable_of_hasCompactSupport hGs).integrableOn
  refine ⟨hGi, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hF x) hGi
    (hFs.is_zero_at_infty.mono_left atTop_le_cocompact)
  rw [h]
  simp

private theorem mo449875_left (q r : ℝ → ℝ) (hq : ∀ x, HasDerivAt q (r x) x)
    (hqc : Continuous q) (hrc : Continuous r) (hqs : HasCompactSupport q) :
    IntegrableOn (fun x : ℝ => (r x + q x) * ((1 / 4 : ℝ) * Real.exp x)) (Iic 0) volume ∧
      ∫ x in Iic (0 : ℝ), (r x + q x) * ((1 / 4 : ℝ) * Real.exp x) ∂volume =
        q 0 * (1 / 4 : ℝ) := by
  have hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ => q y * ((1 / 4 : ℝ) * Real.exp y))
      ((r x + q x) * ((1 / 4 : ℝ) * Real.exp x)) x := fun x =>
    ((hq x).mul ((Real.hasDerivAt_exp x).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
  have hFs : HasCompactSupport (fun y : ℝ => q y * ((1 / 4 : ℝ) * Real.exp y)) :=
    hqs.mul_right
  have hd : deriv (fun y : ℝ => q y * ((1 / 4 : ℝ) * Real.exp y)) =
      fun x : ℝ => (r x + q x) * ((1 / 4 : ℝ) * Real.exp x) :=
    funext fun x => (hF x).deriv
  have hGs : HasCompactSupport
      (fun x : ℝ => (r x + q x) * ((1 / 4 : ℝ) * Real.exp x)) := by
    have h := hFs.deriv
    rwa [hd] at h
  have hGc : Continuous (fun x : ℝ => (r x + q x) * ((1 / 4 : ℝ) * Real.exp x)) :=
    (hrc.add hqc).mul (continuous_const.mul Real.continuous_exp)
  have hGi : IntegrableOn (fun x : ℝ => (r x + q x) * ((1 / 4 : ℝ) * Real.exp x))
      (Iic 0) volume := (hGc.integrable_of_hasCompactSupport hGs).integrableOn
  refine ⟨hGi, ?_⟩
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hF x) hGi
    (hFs.is_zero_at_infty.mono_left atBot_le_cocompact)
  rw [h]
  simp

private theorem mo449875_weak (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
      OMA.S_mo_449875.p x ∂volume = 0 := by
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) φ := by
    rw [one_add_one_eq_two]
    exact hφ
  obtain ⟨hqd, hrc⟩ := contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp h2).2.2
  have hq : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x => (hqd x).hasDerivAt
  obtain ⟨hRi, hR⟩ := mo449875_right (deriv φ) (deriv (deriv φ)) hq hqd.continuous hrc hφc.deriv
  obtain ⟨hLi, hL⟩ := mo449875_left (deriv φ) (deriv (deriv φ)) hq hqd.continuous hrc hφc.deriv
  have hgp : EqOn
      (fun x : ℝ => (deriv (deriv φ) x - deriv φ x) * ((1 / 4 : ℝ) * Real.exp (-x)))
      (fun x : ℝ => ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
        OMA.S_mo_449875.p x) (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hb : OMA.S_mo_449875.b x = -(1 / 2 : ℝ) := by
      simp [OMA.S_mo_449875.b, not_lt.mpr hx0.le, hx0.ne']
    simp only [hb, mo449875_p_Ici hx0.le]
    ring
  have hgm : EqOn
      (fun x : ℝ => (deriv (deriv φ) x + deriv φ x) * ((1 / 4 : ℝ) * Real.exp x))
      (fun x : ℝ => ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
        OMA.S_mo_449875.p x) (Iio 0) := by
    intro x hx
    have hx0 : x < (0 : ℝ) := hx
    have hb : OMA.S_mo_449875.b x = (1 / 2 : ℝ) := by
      simp [OMA.S_mo_449875.b, hx0]
    simp only [hb, mo449875_p_Iic hx0.le]
    ring
  have hI2 : IntegrableOn
      (fun x : ℝ => ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
        OMA.S_mo_449875.p x) (Ioi 0) volume :=
    hRi.congr_fun hgp measurableSet_Ioi
  have hI1 : IntegrableOn
      (fun x : ℝ => ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) *
        OMA.S_mo_449875.p x) (Iic 0) volume :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr
      ((hLi.mono_set Iio_subset_Iic_self).congr_fun hgm measurableSet_Iio)
  rw [← intervalIntegral.integral_Iic_add_Ioi hI1 hI2, integral_Iic_eq_integral_Iio,
    ← setIntegral_congr_fun measurableSet_Iio hgm, ← setIntegral_congr_fun measurableSet_Ioi hgp,
    ← integral_Iic_eq_integral_Iio, hL, hR]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_449875.main := by
  refine ⟨fun x => ?_, mo449875_integral, mo449875_not_diff, mo449875_weak⟩
  show 0 ≤ (1 / 2 : ℝ) * Real.exp (-|x|)
  positivity

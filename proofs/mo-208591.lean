import OMAStatements.S_mo_208591

open OMA.S_mo_208591
open Real Set MeasureTheory Filter Topology

namespace OMA.P_mo_208591

private theorem gamma_scale {s r : ℝ} (hs : s < 1) (hr : 0 < r) :
    r * (∫ t : ℝ in Ioi 0, exp (-(r * t)) * t ^ (-s)) = r ^ s * Gamma (1 - s) := by
  have he : (1 - s) - 1 = -s := by ring
  have hi := integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hs) hr
  simp only [he, one_div, ← rpow_neg_eq_inv_rpow] at hi
  rw [show (fun t : ℝ => exp (-(r * t)) * t ^ (-s)) =
    (fun t : ℝ => t ^ (-s) * exp (-(r * t))) from funext (fun t => mul_comm _ _), hi,
    ← mul_assoc]
  congr 1
  rw [mul_comm, ← rpow_add_one hr.ne', show -(1 - s) + 1 = s by ring]

private theorem subordination {s lam : ℝ} (hs : 0 < s) (hs1 : s < 1) (hl : 0 ≤ lam) :
    (1 + lam) ^ s - 1 = (s / Gamma (1 - s)) *
      ∫ t : ℝ in Ioi 0, exp (-t) * (1 - exp (-t * lam)) * t ^ (-1 - s) := by
  let r := 1 + lam
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  let k := fun a t : ℝ => exp (-(a * t)) * t ^ (-s)
  let u := fun t : ℝ => exp (-t) - exp (-(r * t))
  let ud := fun t : ℝ => r * exp (-(r * t)) - exp (-t)
  let v := fun t : ℝ => t ^ (-s)
  let vd := fun t : ℝ => -s * t ^ (-s - 1)
  have hform (t : ℝ) : u t = exp (-t) * (1 - exp (-t * lam)) := by
    dsimp [u, r]
    rw [show -((1 + lam) * t) = -t + -t * lam by ring, exp_add]
    ring
  have hu0 {t : ℝ} (ht : 0 < t) : 0 ≤ u t := by
    rw [hform]
    have he : exp (-t * lam) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr he)
  have hub {t : ℝ} (ht : 0 < t) : u t ≤ exp (-t) * (t * lam) := by
    rw [hform]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-t * lam)]) (exp_pos _).le
  have hpow (t : ℝ) (ht : 0 < t) (q : ℝ) : t * t ^ q = t ^ (q + 1) := by
    rw [rpow_add_one ht.ne', mul_comm]
  have haep : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), t ∈ Ioi (0 : ℝ) :=
    self_mem_ae_restrict measurableSet_Ioi
  have hc (q : ℝ) : ContinuousOn (fun t : ℝ => t ^ q) (Ioi 0) :=
    fun t ht => (continuousAt_rpow_const t q (Or.inl (mem_Ioi.mp ht).ne')).continuousWithinAt
  have hck (a : ℝ) : ContinuousOn (k a) (Ioi 0) :=
    (show Continuous (fun t : ℝ => exp (-(a * t))) by fun_prop).continuousOn.mul (hc _)
  have hcu : Continuous u := by dsimp [u]; fun_prop
  have hk1 : IntegrableOn (k 1) (Ioi 0) := by
    simpa [k, show 1 - s - 1 = -s by ring] using GammaIntegral_convergent (sub_pos.mpr hs1)
  have hkr : IntegrableOn (k r) (Ioi 0) := by
    refine hk1.mono_nonneg ((hck r).aestronglyMeasurable measurableSet_Ioi) ?_ ?_
    · filter_upwards [haep] with t ht
      have ht' := mem_Ioi.mp ht
      dsimp [k]
      positivity
    · filter_upwards [haep] with t ht
      have ht' := mem_Ioi.mp ht
      dsimp [k]
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hI : IntegrableOn (fun t => u t * t ^ (-s - 1)) (Ioi 0) := by
    refine (hk1.const_mul lam).mono_nonneg
      ((hcu.continuousOn.mul (hc _)).aestronglyMeasurable measurableSet_Ioi) ?_ ?_
    · filter_upwards [haep] with t ht
      exact mul_nonneg (hu0 ht) (by have := mem_Ioi.mp ht; positivity)
    · filter_upwards [haep] with t ht
      have ht' := mem_Ioi.mp ht
      calc
        u t * t ^ (-s - 1) ≤ (exp (-t) * (t * lam)) * t ^ (-s - 1) :=
          mul_le_mul_of_nonneg_right (hub ht) (by positivity)
        _ = lam * (exp (-t) * (t * t ^ (-s - 1))) := by ring
        _ = lam * k 1 t := by rw [hpow t ht', show -s - 1 + 1 = -s by ring]; simp [k]
  have hleft : (fun t : ℝ => u t * vd t) =
      (fun t => -s * (u t * t ^ (-s - 1))) := by ext t; dsimp [vd]; ring
  have hright : (fun t : ℝ => ud t * v t) = (fun t => r * k r t - k 1 t) := by
    ext t
    simp [ud, v, k]
    ring
  have huv' : IntegrableOn (u * vd) (Ioi 0) := by
    change IntegrableOn (fun t => u t * vd t) _
    rw [hleft]
    exact hI.const_mul (-s)
  have hu'v : IntegrableOn (ud * v) (Ioi 0) := by
    change IntegrableOn (fun t => ud t * v t) _
    rw [hright]
    exact (hkr.const_mul r).sub hk1
  have hu (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : HasDerivAt u (ud t) t := by
    have h₁ : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h₂ : HasDerivAt (fun x : ℝ => exp (-(r * x))) (-r * exp (-(r * t))) t := by
      simpa [mul_comm (exp (-(r * t))) r] using (((hasDerivAt_id t).const_mul r).neg).exp
    have he : -exp (-t) - -r * exp (-(r * t)) = ud t := by dsimp [ud]; ring
    exact he ▸ h₁.sub h₂
  have hv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt v (vd t) t :=
    hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp ht).ne')
  have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim := (continuousAt_rpow_const (0 : ℝ) (1 - s) (Or.inr (by linarith))).tendsto
    rw [zero_rpow (sub_ne_zero.mpr (ne_of_gt hs1))] at hlim
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun t : ℝ => lam * t ^ (1 - s)) _ _ from
      by simpa using (hlim.mono_left nhdsWithin_le_nhds).const_mul lam)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioi (0 : ℝ))
      exact mul_nonneg (hu0 ht) (by have := mem_Ioi.mp ht; dsimp [v]; positivity)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioi (0 : ℝ))
      have ht' := mem_Ioi.mp ht
      have he : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hle := (hub ht).trans (mul_le_of_le_one_left (mul_nonneg ht'.le hl) he)
      change u t * t ^ (-s) ≤ _
      calc
        _ ≤ (t * lam) * t ^ (-s) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = lam * (t * t ^ (-s)) := by ring
        _ = _ := by rw [hpow t ht', show -s + 1 = 1 - s by ring]
  have htop : Tendsto (u * v) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop hs)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (hu0 ht) (by dsimp [v]; positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have he : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hle : u t ≤ 1 := (sub_le_self _ (exp_pos _).le).trans he
      exact mul_le_of_le_one_left (by positivity : 0 ≤ t ^ (-s)) hle
  have hib := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero htop
  rw [hleft, hright, integral_const_mul, integral_sub (hkr.const_mul r) hk1,
    integral_const_mul, gamma_scale hs1 hr0] at hib
  have hg1 := gamma_scale hs1 (r := 1) zero_lt_one
  simp only [one_mul, one_rpow] at hg1
  have hkval : (∫ t : ℝ in Ioi 0, k 1 t) = Gamma (1 - s) := by simpa [k] using hg1
  rw [hkval] at hib
  have hG := (Gamma_pos_of_pos (sub_pos.mpr hs1)).ne'
  simp only [sub_self, zero_sub] at hib
  simp only [← hform, show -1 - s = -s - 1 by ring]
  change r ^ s - 1 = _
  field_simp
  nlinarith only [hib]

end OMA.P_mo_208591

theorem OMA.solution : type_of% @OMA.S_mo_208591.main := by
  intro s hs hs1
  refine ⟨fun lam hl => OMA.P_mo_208591.subordination hs hs1 hl, ?_⟩
  intro M Ef EfStar h hEf hStar
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hs.le (Gamma_pos_of_pos (sub_pos.mpr hs1)).le)
  refine setIntegral_mono_on hStar hEf measurableSet_Ioi ?_
  intro t ht
  have ht' := mem_Ioi.mp ht
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (h t ht) M) (exp_pos _).le) (by positivity)

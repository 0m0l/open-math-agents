import OMAStatements.S_mo_259373
import Mathlib

open Filter MeasureTheory OMA.S_mo_259373

private lemma hasDerivAt_rpow_pos {s r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => x ^ s) (s * r ^ (s - 1)) r :=
  Real.hasDerivAt_rpow_const (Or.inl hr.ne')

private lemma hyp_integrand_eq (n : ℕ) (s : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ (-(n : ℝ)) * (y ^ s) ^ 2 = y ^ (2 * s - (n : ℝ)) := by
  rw [← Real.rpow_natCast (y ^ s) 2, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
  congr 1; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_259373.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Radial hyperbolic Laplacian spectrum and Selberg 1/4 threshold
    intro n s t y hy
    have hpos_ev : Set.Ioi (0 : ℝ) ∈ nhds y := Ioi_mem_nhds hy
    have hpow_d1 : ∀ r : ℝ, 0 < r → deriv (fun x : ℝ => x ^ s) r = s * r ^ (s - 1) :=
      fun r hr => (hasDerivAt_rpow_pos hr).deriv
    have hpow_d2 : deriv (deriv (fun x : ℝ => x ^ s)) y = s * (s - 1) * y ^ (s - 2) := by
      have hev : deriv (fun x : ℝ => x ^ s) =ᶠ[nhds y] fun r => s * r ^ (s - 1) :=
        Filter.eventually_of_mem hpos_ev fun r hr => hpow_d1 r (Set.mem_Ioi.mp hr)
      have h := ((hasDerivAt_rpow_pos (s := s - 1) hy).const_mul s).congr_of_eventuallyEq hev
      rw [h.deriv]; rw [show s - 1 - 1 = s - 2 by ring]; ring
    have heig1 : hypLap n (fun r => r ^ s) y = s * ((n : ℝ) - 1 - s) * y ^ s := by
      rw [hypLap, hpow_d2, hpow_d1 y hy]
      have h1 : y ^ 2 * y ^ (s - 2) = y ^ s := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]; congr 1; push_cast; ring
      have h2 : y * y ^ (s - 1) = y ^ s := by
        conv_lhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy]; congr 1; ring
      calc -(y ^ 2) * (s * (s - 1) * y ^ (s - 2)) + ((n : ℝ) - 2) * y * (s * y ^ (s - 1))
          = -s * (s - 1) * (y ^ 2 * y ^ (s - 2)) + ((n : ℝ) - 2) * s * (y * y ^ (s - 1)) := by ring
        _ = -s * (s - 1) * y ^ s + ((n : ℝ) - 2) * s * y ^ s := by rw [h1, h2]
        _ = s * ((n : ℝ) - 1 - s) * y ^ s := by ring
    set α : ℝ := ((n : ℝ) - 1) / 2
    let φ : ℝ → ℝ := fun r => r ^ α * Real.cos (t * Real.log r)
    have hφ_d1 : ∀ r : ℝ, 0 < r →
        HasDerivAt φ (r ^ (α - 1) * (α * Real.cos (t * Real.log r) - t * Real.sin (t * Real.log r))) r := by
      intro r hr
      have hp : HasDerivAt (fun x : ℝ => x ^ α) (α * r ^ (α - 1)) r := hasDerivAt_rpow_pos hr
      have hl : HasDerivAt (fun x : ℝ => t * Real.log x) (t * r⁻¹) r :=
        (Real.hasDerivAt_log hr.ne').const_mul t
      have hc : HasDerivAt (fun x : ℝ => Real.cos (t * Real.log x)) (-Real.sin (t * Real.log r) * (t * r⁻¹)) r := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (t * Real.log r)).comp r hl
      refine (hp.mul hc).congr_deriv ?_
      have hrp : r ^ α * r⁻¹ = r ^ (α - 1) := by
        rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; rfl
      calc α * r ^ (α - 1) * Real.cos (t * Real.log r) +
            r ^ α * (-Real.sin (t * Real.log r) * (t * r⁻¹))
          = α * r ^ (α - 1) * Real.cos (t * Real.log r) -
            t * Real.sin (t * Real.log r) * (r ^ α * r⁻¹) := by ring
        _ = r ^ (α - 1) * (α * Real.cos (t * Real.log r) - t * Real.sin (t * Real.log r)) := by
            rw [hrp]; ring
    have hφ_d2 : deriv (deriv φ) y =
        y ^ (α - 2) * ((α * (α - 1) - t ^ 2) * Real.cos (t * Real.log y) -
          t * (2 * α - 1) * Real.sin (t * Real.log y)) := by
      have hev : deriv φ =ᶠ[nhds y]
          fun r => r ^ (α - 1) * (α * Real.cos (t * Real.log r) - t * Real.sin (t * Real.log r)) :=
        Filter.eventually_of_mem hpos_ev fun r hr => (hφ_d1 r (Set.mem_Ioi.mp hr)).deriv
      have hp : HasDerivAt (fun x : ℝ => x ^ (α - 1)) ((α - 1) * y ^ (α - 2)) y := by
        have h := hasDerivAt_rpow_pos (s := α - 1) hy
        exact h.congr_deriv (by rw [show α - 1 - 1 = α - 2 by ring])
      have hl : HasDerivAt (fun x : ℝ => t * Real.log x) (t * y⁻¹) y :=
        (Real.hasDerivAt_log hy.ne').const_mul t
      have hc : HasDerivAt (fun x : ℝ => Real.cos (t * Real.log x)) (-Real.sin (t * Real.log y) * (t * y⁻¹)) y := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (t * Real.log y)).comp y hl
      have hs : HasDerivAt (fun x : ℝ => Real.sin (t * Real.log x)) (Real.cos (t * Real.log y) * (t * y⁻¹)) y := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (t * Real.log y)).comp y hl
      have hsub := (hc.const_mul α).sub (hs.const_mul t)
      have hm := (hp.mul hsub).congr_of_eventuallyEq hev
      rw [hm.deriv]
      have hyp : y ^ (α - 1) * y⁻¹ = y ^ (α - 2) := by
        rw [← Real.rpow_neg_one y, ← Real.rpow_add hy]; congr 1; ring
      dsimp only [Pi.sub_apply]
      calc (α - 1) * y ^ (α - 2) * (α * Real.cos (t * Real.log y) - t * Real.sin (t * Real.log y)) +
            y ^ (α - 1) * (α * (-Real.sin (t * Real.log y) * (t * y⁻¹)) -
              t * (Real.cos (t * Real.log y) * (t * y⁻¹)))
          = (α - 1) * y ^ (α - 2) * (α * Real.cos (t * Real.log y) - t * Real.sin (t * Real.log y)) +
            (y ^ (α - 1) * y⁻¹) * (-α * t * Real.sin (t * Real.log y) - t ^ 2 * Real.cos (t * Real.log y)) := by ring
        _ = y ^ (α - 2) * ((α * (α - 1) - t ^ 2) * Real.cos (t * Real.log y) -
              t * (2 * α - 1) * Real.sin (t * Real.log y)) := by rw [hyp]; ring
    have heig2 : hypLap n φ y = (α ^ 2 + t ^ 2) * φ y := by
      rw [hypLap, hφ_d2, (hφ_d1 y hy).deriv]
      have h1 : y ^ 2 * y ^ (α - 2) = y ^ α := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]; congr 1; push_cast; ring
      have h2 : y * y ^ (α - 1) = y ^ α := by
        conv_lhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy]; congr 1; ring
      have hna : (n : ℝ) - 2 = 2 * α - 1 := by simp only [α]; ring
      change -(y ^ 2) * (y ^ (α - 2) * _) + ((n : ℝ) - 2) * y * (y ^ (α - 1) * _) = (α ^ 2 + t ^ 2) * (y ^ α * _)
      rw [hna]
      calc -(y ^ 2) * (y ^ (α - 2) * ((α * (α - 1) - t ^ 2) * Real.cos (t * Real.log y) -
              t * (2 * α - 1) * Real.sin (t * Real.log y))) +
            (2 * α - 1) * y * (y ^ (α - 1) * (α * Real.cos (t * Real.log y) -
              t * Real.sin (t * Real.log y)))
          = -(y ^ 2 * y ^ (α - 2)) * ((α * (α - 1) - t ^ 2) * Real.cos (t * Real.log y) -
              t * (2 * α - 1) * Real.sin (t * Real.log y)) +
            (2 * α - 1) * (y * y ^ (α - 1)) * (α * Real.cos (t * Real.log y) -
              t * Real.sin (t * Real.log y)) := by ring
        _ = -y ^ α * ((α * (α - 1) - t ^ 2) * Real.cos (t * Real.log y) -
              t * (2 * α - 1) * Real.sin (t * Real.log y)) +
            (2 * α - 1) * y ^ α * (α * Real.cos (t * Real.log y) -
              t * Real.sin (t * Real.log y)) := by rw [h1, h2]
        _ = (α ^ 2 + t ^ 2) * (y ^ α * Real.cos (t * Real.log y)) := by ring
    refine ⟨heig1, by ring, heig2, by nlinarith [sq_nonneg (s - 1 / 2)], ?_⟩
    constructor
    · intro hlt heq; subst heq; norm_num at hlt
    · intro hne; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · -- (2) L^2 integrability dichotomy in hyperbolic volume y^{-n} dy
    intro n s T hT
    have hae : (fun y => y ^ (-(n : ℝ)) * (y ^ s) ^ 2) =ᵐ[volume.restrict (Set.Ioi T)]
        fun y => y ^ (2 * s - (n : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact hyp_integrand_eq n s (lt_trans hT (Set.mem_Ioi.mp hy))
    have hiff : IntegrableOn (fun y => y ^ (2 * s - (n : ℝ))) (Set.Ioi T) volume ↔
        2 * s - (n : ℝ) < -1 := integrableOn_Ioi_rpow_iff hT
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, integrable_congr hae, ← IntegrableOn, hiff]
      constructor <;> intro h <;> linarith
    · intro hs
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (fun y hy => hyp_integrand_eq n s (lt_trans hT (Set.mem_Ioi.mp hy)))]
      rw [integral_Ioi_rpow_of_lt (by linarith) hT]
      have hden : (n : ℝ) - 1 - 2 * s ≠ 0 := by linarith
      rw [show 2 * s - (n : ℝ) + 1 = -((n : ℝ) - 1 - 2 * s) by ring]
      field_simp [hden]
  · -- (3) Sharp McKean spectral-gap inequality on [a, b]
    intro n u a b hn hu ha0 hab hua
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hu_cont : Continuous u := hu.continuous
    have hdu_cont : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
    have hpos : ∀ y ∈ Set.uIcc a b, 0 < y := fun y hy => by
      rw [Set.uIcc_of_le hab] at hy; linarith [hy.1]
    have hF_deriv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun x => -x ^ (1 - (n : ℝ)) * (u x) ^ 2)
          (((n : ℝ) - 1) * (y ^ (-(n : ℝ)) * (u y) ^ 2) - 2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y)) y := by
      intro y hy
      have hy0 : 0 < y := hpos y hy
      have h1 : HasDerivAt (fun x : ℝ => -x ^ (1 - (n : ℝ))) (((n : ℝ) - 1) * y ^ (-(n : ℝ))) y := by
        have h := (hasDerivAt_rpow_pos (s := 1 - (n : ℝ)) hy0).neg
        exact h.congr_deriv (by rw [show 1 - (n : ℝ) - 1 = -(n : ℝ) by ring]; ring)
      have h2 : HasDerivAt (fun x => (u x) ^ 2) (2 * u y * deriv u y) y :=
        ((hu_diff y).hasDerivAt.pow 2).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hc_pow : ∀ r : ℝ, ContinuousOn (fun y : ℝ => y ^ r) (Set.uIcc a b) :=
      fun r => continuousOn_id.rpow_const fun y hy => Or.inl (hpos y hy).ne'
    have hc1 : ContinuousOn (fun y => y ^ (-(n : ℝ)) * (u y) ^ 2) (Set.uIcc a b) :=
      (hc_pow (-(n : ℝ))).mul (hu_cont.pow 2).continuousOn
    have hc2 : ContinuousOn (fun y => y ^ (1 - (n : ℝ)) * u y * deriv u y) (Set.uIcc a b) :=
      ((hc_pow (1 - (n : ℝ))).mul hu_cont.continuousOn).mul hdu_cont.continuousOn
    have hc3 : ContinuousOn (fun y => y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) (Set.uIcc a b) :=
      (hc_pow (2 - (n : ℝ))).mul (hdu_cont.pow 2).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (((hc1.const_mul ((n : ℝ) - 1)).sub (hc2.const_mul 2)).intervalIntegrable)
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hc1.const_mul ((n : ℝ) - 1)).intervalIntegrable)
      ((hc2.const_mul 2).intervalIntegrable)
    change ∫ y in a..b, (((n : ℝ) - 1) * (y ^ (-(n : ℝ)) * (u y) ^ 2) - 2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y)) = _ at hftc
    change ∫ y in a..b, (((n : ℝ) - 1) * (y ^ (-(n : ℝ)) * (u y) ^ 2) - 2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y)) =
      (∫ y in a..b, ((n : ℝ) - 1) * (y ^ (-(n : ℝ)) * (u y) ^ 2)) -
        ∫ y in a..b, 2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y) at hsub
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
    rw [hua, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hftc
    have hid : ((n : ℝ) - 1) * ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2 =
        -b ^ (1 - (n : ℝ)) * (u b) ^ 2 + 2 * ∫ y in a..b, y ^ (1 - (n : ℝ)) * u y * deriv u y := by
      linarith
    refine ⟨hid, ?_⟩
    have hbd : 0 ≤ b ^ (1 - (n : ℝ)) * (u b) ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
    have hpoint : ∀ y ∈ Set.Icc a b,
        2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y) ≤
          (((n : ℝ) - 1) / 2) * (y ^ (-(n : ℝ)) * (u y) ^ 2) +
            (2 / ((n : ℝ) - 1)) * (y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hsq1 : (y ^ (-(n : ℝ) / 2)) ^ 2 = y ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy0.le]; congr 1; push_cast; ring
      have hsq2 : (y ^ ((2 - (n : ℝ)) / 2)) ^ 2 = y ^ (2 - (n : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy0.le]; congr 1; push_cast; ring
      have hmix : y ^ (-(n : ℝ) / 2) * y ^ ((2 - (n : ℝ)) / 2) = y ^ (1 - (n : ℝ)) := by
        rw [← Real.rpow_add hy0]; congr 1; ring
      set A := y ^ (-(n : ℝ) / 2) * u y
      set B := y ^ ((2 - (n : ℝ)) / 2) * deriv u y
      have hAB : 2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y) = 2 * A * B := by
        dsimp only [A, B]; rw [← hmix]; ring
      have hA2 : y ^ (-(n : ℝ)) * (u y) ^ 2 = A ^ 2 := by dsimp only [A]; rw [mul_pow, hsq1]
      have hB2 : y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2 = B ^ 2 := by dsimp only [B]; rw [mul_pow, hsq2]
      rw [hAB, hA2, hB2]
      have hnonneg : 0 ≤ (((n : ℝ) - 1) * A - 2 * B) ^ 2 := sq_nonneg _
      have hexp : (((n : ℝ) - 1) / 2 * A ^ 2 + 2 / ((n : ℝ) - 1) * B ^ 2 - 2 * A * B) * (2 * ((n : ℝ) - 1)) =
          (((n : ℝ) - 1) * A - 2 * B) ^ 2 := by
        field_simp [hn1_pos.ne']; ring
      nlinarith [hn1_pos]
    have hle : ∫ y in a..b, 2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y) ≤
        ∫ y in a..b, ((((n : ℝ) - 1) / 2) * (y ^ (-(n : ℝ)) * (u y) ^ 2) +
          (2 / ((n : ℝ) - 1)) * (y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2)) :=
      intervalIntegral.integral_mono_on hab
        (hc2.const_mul 2).intervalIntegrable
        (((hc1.const_mul (((n : ℝ) - 1) / 2)).add (hc3.const_mul (2 / ((n : ℝ) - 1)))).intervalIntegrable)
        hpoint
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((hc1.const_mul (((n : ℝ) - 1) / 2)).intervalIntegrable)
      ((hc3.const_mul (2 / ((n : ℝ) - 1))).intervalIntegrable)
    change ∫ y in a..b, ((((n : ℝ) - 1) / 2) * (y ^ (-(n : ℝ)) * (u y) ^ 2) +
        (2 / ((n : ℝ) - 1)) * (y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2)) =
      (∫ y in a..b, (((n : ℝ) - 1) / 2) * (y ^ (-(n : ℝ)) * (u y) ^ 2)) +
        ∫ y in a..b, (2 / ((n : ℝ) - 1)) * (y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) at hadd
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hadd
    rw [intervalIntegral.integral_const_mul] at hle
    have hcomb : (((n : ℝ) - 1) / 2) * ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2 ≤
        (2 / ((n : ℝ) - 1)) * ∫ y in a..b, y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2 := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hcomb (div_nonneg hn1_pos.le (by norm_num : (0 : ℝ) ≤ 2))
    have hlhs : ((n : ℝ) - 1) / 2 * (((n : ℝ) - 1) / 2 * ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2) =
        ((n : ℝ) - 1) ^ 2 / 4 * ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2 := by ring
    have hrhs : ((n : ℝ) - 1) / 2 * (2 / ((n : ℝ) - 1) * ∫ y in a..b, y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) =
        ∫ y in a..b, y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2 := by
      field_simp [hn1_pos.ne']
    linarith

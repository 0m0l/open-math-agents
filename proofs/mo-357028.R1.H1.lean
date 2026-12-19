import OMAReductions.R_mo_357028_R1

-- Step mo-357028.R1.H1: hypothesis H1 of reduction mo-357028.R1
-- Credit: @shirasemory

noncomputable section

open MeasureTheory Filter Topology Real Set

namespace OMA.Proof_mo_357028_R1_H1

open OMA.S_mo_357028

private lemma sq_integral_mul_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, f t * g t
  set C := ∫ t in a..b, g t ^ 2
  have hquad : ∀ r : ℝ, 0 ≤ A + 2 * r * B + r ^ 2 * C := by
    intro r
    have hnn : 0 ≤ ∫ t in a..b, (f t + r * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
    have hexp :
        (∫ t in a..b, (f t + r * g t) ^ 2) = A + 2 * r * B + r ^ 2 * C := by
      have hpt : (fun t => (f t + r * g t) ^ 2) =
          fun t => f t ^ 2 + (2 * r) * (f t * g t) + r ^ 2 * g t ^ 2 := by
        ext t; ring
      rw [hpt]
      have hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
        (hf.pow 2).intervalIntegrable a b
      have hfg : IntervalIntegrable (fun t => (2 * r) * (f t * g t)) volume a b :=
        ((hf.mul hg).const_mul (2 * r)).intervalIntegrable a b
      have hg2 : IntervalIntegrable (fun t => r ^ 2 * g t ^ 2) volume a b :=
        ((hg.pow 2).const_mul (r ^ 2)).intervalIntegrable a b
      rw [intervalIntegral.integral_add (hf2.add hfg) hg2,
        intervalIntegral.integral_add hf2 hfg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  rcases hC_nn.eq_or_lt with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad (-(A + 1) / (2 * B))
      rw [← hC0] at h
      have hsimp : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
        field_simp [hBne]
      linarith
    rw [hB0, ← hC0]
    norm_num
  · have h := hquad (-B / C)
    have hsimp : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hCpos.ne']
      ring
    rw [hsimp] at h
    have hle : B ^ 2 / C ≤ A := by linarith
    exact (div_le_iff₀ hCpos).mp hle

private lemma tendsto_pi_mul_div_sin :
    Tendsto (fun ε : ℝ => (Real.pi * ε) / Real.sin (Real.pi * ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t)) Real.pi 0 := by
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul Real.pi
    have h := (Real.hasDerivAt_sin (Real.pi * 0)).comp (h := fun t : ℝ => Real.pi * t) 0 hlin
    apply h.congr_deriv
    simp [mul_zero, Real.cos_zero]
  have hslope := hsin.tendsto_slope_zero_right
  have hdiv : Tendsto (fun ε : ℝ => Real.sin (Real.pi * ε) / ε) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hinv := (hdiv.inv₀ Real.pi_ne_zero).const_mul Real.pi
  rw [mul_inv_cancel₀ Real.pi_ne_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεne : ε ≠ 0 := ne_of_gt hε
  field_simp [hεne]

private lemma dirichlet_poincare_unit {f f' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hcont' : Continuous f')
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, f t ^ 2) ≤ ∫ t in (0 : ℝ)..1, f' t ^ 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  let psi : ℝ → ℝ := fun t => Real.pi * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) * f t ^ 2
  let psi' : ℝ → ℝ := fun t =>
    -(Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2) * f t ^ 2 +
      2 * Real.pi * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) * f t * f' t
  have hsin_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * t) := by
    intro t ht
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos Real.pi_pos ht.1
    · nlinarith [Real.pi_pos, ht.2]
  have hpsi_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt psi (psi' t) t := by
    intro t ht
    have hsne : Real.sin (Real.pi * t) ≠ 0 := (hsin_pos t ht).ne'
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id' t).const_mul Real.pi
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (Real.pi * s))
        (-Real.sin (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_cos (Real.pi * t)).comp (h := fun s => Real.pi * s) t hlin
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s))
        (Real.cos (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_sin (Real.pi * t)).comp (h := fun s => Real.pi * s) t hlin
    have hcot : HasDerivAt (fun s : ℝ => Real.cos (Real.pi * s) / Real.sin (Real.pi * s))
        (-Real.pi / Real.sin (Real.pi * t) ^ 2) t := by
      apply (hcos.div hsin hsne).congr_deriv
      congr 1
      have htrig := Real.sin_sq_add_cos_sq (Real.pi * t)
      calc
        -Real.sin (Real.pi * t) * Real.pi * Real.sin (Real.pi * t) -
            Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi)
            = -Real.pi * (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) := by ring
        _ = -Real.pi := by rw [htrig, mul_one]
    have hf2 : HasDerivAt (fun s : ℝ => f s ^ 2) (2 * f t * f' t) t := by
      have h := (hasDerivAt_pow 2 (f t)).comp t (hderiv t)
      simpa [Function.comp_def, mul_assoc] using h
    apply ((hcot.const_mul Real.pi).mul hf2).congr_deriv
    dsimp only [psi']
    field_simp [hsne]
  have hpt_le : ∀ t ∈ Ioo (0 : ℝ) 1, psi' t ≤ f' t ^ 2 - Real.pi ^ 2 * f t ^ 2 := by
    intro t ht
    have hsne : Real.sin (Real.pi * t) ≠ 0 := (hsin_pos t ht).ne'
    have hsq : 0 ≤ (f' t - Real.pi * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) * f t) ^ 2 :=
      sq_nonneg _
    have htrig := Real.sin_sq_add_cos_sq (Real.pi * t)
    have hid :
        f' t ^ 2 - Real.pi ^ 2 * f t ^ 2 - psi' t =
          (f' t - Real.pi * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) * f t) ^ 2 := by
      dsimp only [psi']
      field_simp [hsne]
      linear_combination -(Real.pi ^ 2 * f t ^ 2) * htrig
    linarith
  have hineq_eps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
      psi (1 - ε) - psi ε ≤ ∫ t in ε..(1 - ε), (f' t ^ 2 - Real.pi ^ 2 * f t ^ 2) := by
    intro ε hε
    have hle : ε ≤ 1 - ε := by linarith [hε.2]
    have hsub : uIcc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := by
      rw [uIcc_of_le hle]
      intro t ht
      exact ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [hε.1])⟩
    have hcont_psi' : ContinuousOn psi' (uIcc ε (1 - ε)) := by
      have hsin_c : ContinuousOn (fun t => Real.sin (Real.pi * t)) (uIcc ε (1 - ε)) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      have hcos_c : ContinuousOn (fun t => Real.cos (Real.pi * t)) (uIcc ε (1 - ε)) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      have hne : ∀ t ∈ uIcc ε (1 - ε), Real.sin (Real.pi * t) ≠ 0 :=
        fun t ht => (hsin_pos t (hsub ht)).ne'
      dsimp only [psi']
      refine ContinuousOn.add ?_ ?_
      · exact (continuousOn_const.div (hsin_c.pow 2) fun t ht => pow_ne_zero 2 (hne t ht)).neg.mul
          (hcont.pow 2).continuousOn
      · exact ((continuousOn_const.mul (hcos_c.div hsin_c hne)).mul hcont.continuousOn).mul
          hcont'.continuousOn
    have hint_psi' : IntervalIntegrable psi' volume ε (1 - ε) :=
      hcont_psi'.intervalIntegrable
    have hftc : ∫ t in ε..(1 - ε), psi' t = psi (1 - ε) - psi ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hpsi_deriv t (hsub ht)) hint_psi'
    have hint_rhs : IntervalIntegrable (fun t => f' t ^ 2 - Real.pi ^ 2 * f t ^ 2) volume ε (1 - ε) :=
      ((hcont'.pow 2).sub ((hcont.pow 2).const_mul (Real.pi ^ 2))).intervalIntegrable ε (1 - ε)
    have hmono := intervalIntegral.integral_mono_on hle hint_psi' hint_rhs
      (fun t ht => hpt_le t (hsub (by rwa [uIcc_of_le hle])))
    linarith
  have hlim_psi0 : Tendsto psi (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := tendsto_pi_mul_div_sin
    have h2 : Tendsto (fun ε : ℝ => Real.cos (Real.pi * ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => Real.cos (Real.pi * ε)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      simpa [mul_zero, Real.cos_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun ε : ℝ => (f ε - f 0) / ε) (𝓝[>] (0 : ℝ)) (𝓝 (f' 0)) := by
      refine (hderiv 0).tendsto_slope_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [smul_eq_mul, div_eq_inv_mul]
    have h4 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [hf0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := ((h1.mul h2).mul h3).mul h4
    simp only [one_mul, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    dsimp only [psi]
    rw [hf0, sub_zero]
    field_simp [hεne]
  have hlim_psi1 : Tendsto (fun ε : ℝ => psi (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := tendsto_pi_mul_div_sin
    have h2 : Tendsto (fun ε : ℝ => Real.cos (Real.pi * ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => Real.cos (Real.pi * ε)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      simpa [mul_zero, Real.cos_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hderiv_rev : HasDerivAt (fun s : ℝ => f (1 - s)) (-(f' 1)) 0 := by
      have h1 : HasDerivAt f (f' 1) (1 - 0) := by simpa [sub_zero] using hderiv 1
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)
      have h := h1.comp (h := fun s : ℝ => 1 - s) 0 hlin
      apply h.congr_deriv
      ring
    have h3 : Tendsto (fun ε : ℝ => (f (1 - ε) - f 1) / ε) (𝓝[>] (0 : ℝ)) (𝓝 (-(f' 1))) := by
      refine hderiv_rev.tendsto_slope_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [smul_eq_mul, div_eq_inv_mul]
    have h4 : Tendsto (fun ε : ℝ => f (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => f (1 - ε)) := hcont.comp (continuous_const.sub continuous_id)
      simpa [sub_zero, hf1] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hprod := (((h1.mul h2).mul h3).mul h4).neg
    simp only [one_mul, mul_zero, neg_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    dsimp only [psi]
    have hpi : Real.pi * (1 - ε) = Real.pi - Real.pi * ε := by ring
    rw [hpi, Real.sin_pi_sub, Real.cos_pi_sub, hf1, sub_zero]
    field_simp [hεne]
  have hlim_lhs : Tendsto (fun ε : ℝ => psi (1 - ε) - psi ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hlim_psi1.sub hlim_psi0
  let R : ℝ → ℝ := fun t => f' t ^ 2 - Real.pi ^ 2 * f t ^ 2
  have hR_cont : Continuous R := (hcont'.pow 2).sub ((hcont.pow 2).const_mul (Real.pi ^ 2))
  let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, R t
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b => hR_cont.intervalIntegrable a b) 0
  have hlim_rhs :
      Tendsto (fun ε : ℝ => ∫ t in ε..(1 - ε), R t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, R t)) := by
    have h1 : Tendsto (fun ε : ℝ => G (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (G 1)) := by
      have hc : Continuous (fun ε : ℝ => G (1 - ε)) := hG_cont.comp (continuous_const.sub continuous_id)
      simpa [sub_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) :=
      (hG_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hsub := h1.sub h2
    have hG0 : G 0 = 0 := intervalIntegral.integral_same
    rw [hG0, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hR_cont.intervalIntegrable (μ := volume) 0 ε)
      (hR_cont.intervalIntegrable (μ := volume) ε (1 - ε))
    dsimp only [G]
    linarith
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, R t := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε
    exact hineq_eps ε hε
  dsimp only [R] at hnonneg
  have h1 : IntervalIntegrable (fun t : ℝ => f' t ^ 2) volume 0 1 :=
    (hcont'.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ => Real.pi ^ 2 * f t ^ 2) volume 0 1 :=
    ((hcont.pow 2).const_mul (Real.pi ^ 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul] at hnonneg
  linarith

private lemma neumann_poincare_unit {g g' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t) (hcont' : Continuous g')
    (hmean : ∫ t in (0 : ℝ)..1, g t = 0) :
    Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, g t ^ 2) ≤ ∫ t in (0 : ℝ)..1, g' t ^ 2 := by
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG_deriv t).continuousAt
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hG1 : G 1 = 0 := hmean
  have hdir := dirichlet_poincare_unit hG_deriv hcont hG0 hG1
  have hibp : ∫ t in (0 : ℝ)..1, (g t * g t + G t * g' t) = G 1 * g 1 - G 0 * g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hG_deriv t).mul (hderiv t)) ?_
    exact ((hcont.mul hcont).add (hG_cont.mul hcont')).intervalIntegrable 0 1
  rw [hG1, hG0] at hibp
  simp only [zero_mul, sub_zero] at hibp
  have hgg : IntervalIntegrable (fun t : ℝ => g t * g t) volume 0 1 :=
    (hcont.mul hcont).intervalIntegrable 0 1
  have hGg' : IntervalIntegrable (fun t : ℝ => G t * g' t) volume 0 1 :=
    (hG_cont.mul hcont').intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hgg hGg'] at hibp
  have hsq_eq : (∫ t in (0 : ℝ)..1, g t ^ 2) = -(∫ t in (0 : ℝ)..1, G t * g' t) := by
    have h1 : (fun t => g t ^ 2) = fun t => g t * g t := by ext t; ring
    rw [h1]
    linarith
  have hcs := sq_integral_mul_le (zero_le_one : (0 : ℝ) ≤ 1) hG_cont hcont'
  have hsq_le : (∫ t in (0 : ℝ)..1, g t ^ 2) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, G t ^ 2) * (∫ t in (0 : ℝ)..1, g' t ^ 2) := by
    rw [hsq_eq, neg_sq]
    exact hcs
  have hIg_nn : 0 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 :=
    intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (fun t _ => sq_nonneg _)
  have hIg'_nn : 0 ≤ ∫ t in (0 : ℝ)..1, g' t ^ 2 :=
    intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (fun t _ => sq_nonneg _)
  rcases hIg_nn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hIg'_nn
  · have hmul : Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, g t ^ 2) ^ 2 ≤
        (∫ t in (0 : ℝ)..1, g t ^ 2) * (∫ t in (0 : ℝ)..1, g' t ^ 2) := by
      calc
        Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, g t ^ 2) ^ 2
            ≤ Real.pi ^ 2 * ((∫ t in (0 : ℝ)..1, G t ^ 2) * (∫ t in (0 : ℝ)..1, g' t ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
        _ = (Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, G t ^ 2)) * (∫ t in (0 : ℝ)..1, g' t ^ 2) := by ring
        _ ≤ (∫ t in (0 : ℝ)..1, g t ^ 2) * (∫ t in (0 : ℝ)..1, g' t ^ 2) :=
          mul_le_mul_of_nonneg_right hdir hIg'_nn
    nlinarith

private lemma integral_zero_of_anti_symm {h : ℝ → ℝ} (hanti : ∀ y : ℝ, h (1 - y) = -h y) :
    ∫ y in (0 : ℝ)..1, h y = 0 := by
  have h1 := intervalIntegral.integral_comp_sub_left h (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero] at h1
  have h2 : (∫ y in (0 : ℝ)..1, h (1 - y)) = -(∫ y in (0 : ℝ)..1, h y) := by
    have : (fun y => h (1 - y)) = fun y => -(h y) := funext hanti
    rw [this, intervalIntegral.integral_neg]
  linarith

private lemma integral_eq_two_mul_half_of_symm {h : ℝ → ℝ} (hcont : Continuous h)
    (hsym : ∀ y : ℝ, h (1 - y) = h y) :
    ∫ y in (0 : ℝ)..1, h y = 2 * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), h y := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) (1 : ℝ))
  have h2 := intervalIntegral.integral_comp_sub_left h (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
  have hsub1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub1, sub_zero] at h2
  have h3 : (∫ y in (0 : ℝ)..(1 / 2 : ℝ), h (1 - y)) = ∫ y in (0 : ℝ)..(1 / 2 : ℝ), h y := by
    congr 1; ext y; exact hsym y
  linarith

private lemma dirichlet_mean_zero_1d {v v' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt v (v' t) t) (hcont' : Continuous v')
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hmean : ∫ t in (0 : ℝ)..1, v t = 0) :
    2 * Real.pi ^ 2 * (∫ t in (0 : ℝ)..1, v t ^ 2) ≤ ∫ t in (0 : ℝ)..1, v' t ^ 2 := by
  have hcont : Continuous v := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  let ve : ℝ → ℝ := fun y => (v y + v (1 - y)) / 2
  let ve' : ℝ → ℝ := fun y => (v' y - v' (1 - y)) / 2
  let vo : ℝ → ℝ := fun y => (v y - v (1 - y)) / 2
  let vo' : ℝ → ℝ := fun y => (v' y + v' (1 - y)) / 2
  have hrev_deriv : ∀ y : ℝ, HasDerivAt (fun s => v (1 - s)) (-v' (1 - y)) y := fun y => by
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) y := by
      simpa using (hasDerivAt_id' y).const_sub (1 : ℝ)
    have h := (hderiv (1 - y)).comp (h := fun s : ℝ => 1 - s) y hlin
    apply h.congr_deriv
    ring
  have hve_deriv : ∀ y : ℝ, HasDerivAt ve (ve' y) y := fun y => by
    have h := ((hderiv y).add (hrev_deriv y)).div_const 2
    apply h.congr_deriv
    dsimp only [ve']
    ring
  have hvo_deriv : ∀ y : ℝ, HasDerivAt vo (vo' y) y := fun y => by
    have h := ((hderiv y).sub (hrev_deriv y)).div_const 2
    apply h.congr_deriv
    dsimp only [vo']
    ring
  have hve_cont : Continuous ve :=
    (hcont.add (hcont.comp (continuous_const.sub continuous_id))).div_const 2
  have hvo_cont : Continuous vo :=
    (hcont.sub (hcont.comp (continuous_const.sub continuous_id))).div_const 2
  have hve'_cont : Continuous ve' :=
    (hcont'.sub (hcont'.comp (continuous_const.sub continuous_id))).div_const 2
  have hvo'_cont : Continuous vo' :=
    (hcont'.add (hcont'.comp (continuous_const.sub continuous_id))).div_const 2
  have hve_sym : ∀ y : ℝ, ve (1 - y) = ve y := fun y => by
    dsimp only [ve]; rw [sub_sub_cancel]; ring
  have hvo_anti : ∀ y : ℝ, vo (1 - y) = -vo y := fun y => by
    dsimp only [vo]; rw [sub_sub_cancel]; ring
  have hve'_anti : ∀ y : ℝ, ve' (1 - y) = -ve' y := fun y => by
    dsimp only [ve']; rw [sub_sub_cancel]; ring
  have hvo'_sym : ∀ y : ℝ, vo' (1 - y) = vo' y := fun y => by
    dsimp only [vo']; rw [sub_sub_cancel]; ring
  have hcross0 : ∫ y in (0 : ℝ)..1, 2 * (ve y * vo y) = 0 :=
    integral_zero_of_anti_symm fun y => by rw [hve_sym, hvo_anti]; ring
  have hcross1 : ∫ y in (0 : ℝ)..1, 2 * (ve' y * vo' y) = 0 :=
    integral_zero_of_anti_symm fun y => by rw [hve'_anti, hvo'_sym]; ring
  have hpyth0 : (∫ y in (0 : ℝ)..1, v y ^ 2) =
      (∫ y in (0 : ℝ)..1, ve y ^ 2) + ∫ y in (0 : ℝ)..1, vo y ^ 2 := by
    have hpt : (fun y => v y ^ 2) = fun y => ve y ^ 2 + 2 * (ve y * vo y) + vo y ^ 2 := by
      ext y; dsimp only [ve, vo]; ring
    have h1 : IntervalIntegrable (fun y : ℝ => ve y ^ 2) volume 0 1 :=
      (hve_cont.pow 2).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun y : ℝ => 2 * (ve y * vo y)) volume 0 1 :=
      ((hve_cont.mul hvo_cont).const_mul 2).intervalIntegrable 0 1
    have h12 : IntervalIntegrable (fun y : ℝ => ve y ^ 2 + 2 * (ve y * vo y)) volume 0 1 :=
      h1.add h2
    have h3 : IntervalIntegrable (fun y : ℝ => vo y ^ 2) volume 0 1 :=
      (hvo_cont.pow 2).intervalIntegrable 0 1
    rw [hpt, intervalIntegral.integral_add h12 h3, intervalIntegral.integral_add h1 h2,
      hcross0, add_zero]
  have hpyth1 : (∫ y in (0 : ℝ)..1, v' y ^ 2) =
      (∫ y in (0 : ℝ)..1, ve' y ^ 2) + ∫ y in (0 : ℝ)..1, vo' y ^ 2 := by
    have hpt : (fun y => v' y ^ 2) = fun y => ve' y ^ 2 + 2 * (ve' y * vo' y) + vo' y ^ 2 := by
      ext y; dsimp only [ve', vo']; ring
    have h1 : IntervalIntegrable (fun y : ℝ => ve' y ^ 2) volume 0 1 :=
      (hve'_cont.pow 2).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun y : ℝ => 2 * (ve' y * vo' y)) volume 0 1 :=
      ((hve'_cont.mul hvo'_cont).const_mul 2).intervalIntegrable 0 1
    have h12 : IntervalIntegrable (fun y : ℝ => ve' y ^ 2 + 2 * (ve' y * vo' y)) volume 0 1 :=
      h1.add h2
    have h3 : IntervalIntegrable (fun y : ℝ => vo' y ^ 2) volume 0 1 :=
      (hvo'_cont.pow 2).intervalIntegrable 0 1
    rw [hpt, intervalIntegral.integral_add h12 h3, intervalIntegral.integral_add h1 h2,
      hcross1, add_zero]
  -- Bound on vo via dirichlet_poincare_unit on [0, 1/2]
  have hvo_bound : 4 * Real.pi ^ 2 * (∫ y in (0 : ℝ)..1, vo y ^ 2) ≤
      ∫ y in (0 : ℝ)..1, vo' y ^ 2 := by
    let ho : ℝ → ℝ := fun s => vo (s / 2)
    let ho' : ℝ → ℝ := fun s => vo' (s / 2) / 2
    have hho_deriv : ∀ s : ℝ, HasDerivAt ho (ho' s) s := fun s => by
      have h := (hvo_deriv (s / 2)).comp (h := fun t => t / 2) s ((hasDerivAt_id' s).div_const 2)
      apply h.congr_deriv
      dsimp only [ho']
      ring
    have hho'_cont : Continuous ho' :=
      (hvo'_cont.comp (continuous_id.div_const 2)).div_const 2
    have hho0 : ho 0 = 0 := by dsimp only [ho, vo]; norm_num [hv0, hv1]
    have hho1 : ho 1 = 0 := by dsimp only [ho, vo]; norm_num
    have hdir := dirichlet_poincare_unit hho_deriv hho'_cont hho0 hho1
    have hsc0 : (∫ s in (0 : ℝ)..1, ho s ^ 2) = 2 * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), vo y ^ 2 := by
      have := intervalIntegral.integral_comp_div (f := fun y => vo y ^ 2) (a := (0 : ℝ)) (b := 1)
        (c := (2 : ℝ)) (by norm_num)
      simpa [ho, zero_div, smul_eq_mul] using this
    have hsc1 : (∫ s in (0 : ℝ)..1, ho' s ^ 2) = (1 / 2) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), vo' y ^ 2 := by
      have hpt : (fun s => ho' s ^ 2) = fun s => (1 / 4 : ℝ) * (vo' (s / 2) ^ 2) := by
        ext s; dsimp only [ho']; ring
      rw [hpt, intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_div (f := fun y => vo' y ^ 2) (a := (0 : ℝ)) (b := 1)
        (c := (2 : ℝ)) (by norm_num)
      simp only [zero_div, smul_eq_mul] at this
      rw [this]
      ring
    have hsym0 := integral_eq_two_mul_half_of_symm (h := fun y => vo y ^ 2) (hvo_cont.pow 2)
      (fun y => by rw [hvo_anti]; ring)
    have hsym1 := integral_eq_two_mul_half_of_symm (h := fun y => vo' y ^ 2) (hvo'_cont.pow 2)
      (fun y => by rw [hvo'_sym])
    rw [hsc0, hsc1] at hdir
    rw [hsym0, hsym1]
    linarith
  -- Bound on ve via neumann_poincare_unit on [0, 1/2]
  have hve_bound : 4 * Real.pi ^ 2 * (∫ y in (0 : ℝ)..1, ve y ^ 2) ≤
      ∫ y in (0 : ℝ)..1, ve' y ^ 2 := by
    let he : ℝ → ℝ := fun s => ve (s / 2)
    let he' : ℝ → ℝ := fun s => ve' (s / 2) / 2
    have hhe_deriv : ∀ s : ℝ, HasDerivAt he (he' s) s := fun s => by
      have h := (hve_deriv (s / 2)).comp (h := fun t => t / 2) s ((hasDerivAt_id' s).div_const 2)
      apply h.congr_deriv
      dsimp only [he']
      ring
    have hhe'_cont : Continuous he' :=
      (hve'_cont.comp (continuous_id.div_const 2)).div_const 2
    have hve_mean : ∫ y in (0 : ℝ)..1, ve y = 0 := by
      have hrev := intervalIntegral.integral_comp_sub_left v (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [sub_self, sub_zero] at hrev
      have hpt : (fun y => ve y) = fun y => (1 / 2 : ℝ) * (v y + v (1 - y)) := by
        ext y; dsimp only [ve]; ring
      have h1 : IntervalIntegrable v volume 0 1 := hcont.intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun y : ℝ => v (1 - y)) volume 0 1 :=
        (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
      rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
        hrev, hmean]
      ring
    have hhe_mean : ∫ s in (0 : ℝ)..1, he s = 0 := by
      have hhalf := integral_eq_two_mul_half_of_symm hve_cont hve_sym
      have hsc := intervalIntegral.integral_comp_div (f := ve) (a := (0 : ℝ)) (b := 1)
        (c := (2 : ℝ)) (by norm_num)
      simp only [zero_div, smul_eq_mul] at hsc
      dsimp only [he]
      linarith
    have hneu := neumann_poincare_unit hhe_deriv hhe'_cont hhe_mean
    have hsc0 : (∫ s in (0 : ℝ)..1, he s ^ 2) = 2 * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), ve y ^ 2 := by
      have := intervalIntegral.integral_comp_div (f := fun y => ve y ^ 2) (a := (0 : ℝ)) (b := 1)
        (c := (2 : ℝ)) (by norm_num)
      simpa [he, zero_div, smul_eq_mul] using this
    have hsc1 : (∫ s in (0 : ℝ)..1, he' s ^ 2) = (1 / 2) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), ve' y ^ 2 := by
      have hpt : (fun s => he' s ^ 2) = fun s => (1 / 4 : ℝ) * (ve' (s / 2) ^ 2) := by
        ext s; dsimp only [he']; ring
      rw [hpt, intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_div (f := fun y => ve' y ^ 2) (a := (0 : ℝ)) (b := 1)
        (c := (2 : ℝ)) (by norm_num)
      simp only [zero_div, smul_eq_mul] at this
      rw [this]
      ring
    have hsym0 := integral_eq_two_mul_half_of_symm (h := fun y => ve y ^ 2) (hve_cont.pow 2)
      (fun y => by rw [hve_sym])
    have hsym1 := integral_eq_two_mul_half_of_symm (h := fun y => ve' y ^ 2) (hve'_cont.pow 2)
      (fun y => by rw [hve'_anti]; ring)
    rw [hsc0, hsc1] at hneu
    rw [hsym0, hsym1]
    linarith
  have hv_nn : 0 ≤ ∫ y in (0 : ℝ)..1, v y ^ 2 :=
    intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (fun y _ => sq_nonneg _)
  nlinarith [sq_nonneg Real.pi]

private lemma intervalIntegral_swap_unit {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y) := by
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hint : Integrable F ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hsub : Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  exact MeasureTheory.integral_integral_swap (f := fun x y => F (x, y)) hint

private lemma poincare_2d {u : ℝ × ℝ → ℝ} (hu : Admissible u) :
    sqNorm u ≤ 1 / (2 * Real.pi ^ 2) * energy u := by
  rcases hu with ⟨hc1, hbd, hmean⟩
  have hu_cont : Continuous u := hc1.continuous
  have hfderiv_cont : Continuous (fderiv ℝ u) := hc1.continuous_fderiv one_ne_zero
  let ux : ℝ × ℝ → ℝ := fun p => fderiv ℝ u p (1, 0)
  let uy : ℝ × ℝ → ℝ := fun p => fderiv ℝ u p (0, 1)
  have hux_cont : Continuous ux :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hfderiv_cont
  have huy_cont : Continuous uy :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hfderiv_cont
  have hderiv_x : ∀ x y : ℝ, HasDerivAt (fun s => u (s, y)) (ux (x, y)) x := by
    intro x y
    have hf := (hc1.differentiable one_ne_zero (x, y)).hasFDerivAt
    have hg : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact hf.comp_hasDerivAt x hg
  have hderiv_y : ∀ x y : ℝ, HasDerivAt (fun s => u (x, s)) (uy (x, y)) y := by
    intro x y
    have hf := (hc1.differentiable one_ne_zero (x, y)).hasFDerivAt
    have hg : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    exact hf.comp_hasDerivAt y hg
  let ubar : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..1, u (x, y)
  let ubar' : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..1, uy (x, y)
  have hubar_deriv : ∀ y₀ : ℝ, HasDerivAt ubar (ubar' y₀) y₀ := by
    intro y₀
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y₀ 1) :=
      isCompact_Icc.prod (isCompact_closedBall y₀ 1)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn huy_cont.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y x => u (x, y)) (F' := fun y x => uy (x, y))
      (s := Metric.ball y₀ 1) (bound := fun _ => C)
      (Metric.ball_mem_nhds y₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun y =>
        (hu_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact (hu_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    · exact (huy_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun x hx y hy => ?_
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
      exact hC (x, y) ⟨Set.Ioc_subset_Icc_self hx, Metric.ball_subset_closedBall hy⟩
    · exact continuous_const.intervalIntegrable 0 1
    · exact Eventually.of_forall fun x _ y _ => hderiv_y x y
  have hubar'_cont : Continuous ubar' :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => uy (x, y)) (huy_cont.comp continuous_swap) (0 : ℝ) 1
  have hubar_cont : Continuous ubar :=
    continuous_iff_continuousAt.mpr fun y => (hubar_deriv y).continuousAt
  have hubar0 : ubar 0 = 0 := by
    dsimp only [ubar]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      (fun x hx => by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx; exact (hbd x hx).1)]
    simp
  have hubar1 : ubar 1 = 0 := by
    dsimp only [ubar]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      (fun x hx => by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx; exact (hbd x hx).2)]
    simp
  have hubar_mean : ∫ y in (0 : ℝ)..1, ubar y = 0 := by
    dsimp only [ubar]
    rw [← intervalIntegral_swap_unit hu_cont]
    exact hmean
  have hubar_poincare := dirichlet_mean_zero_1d hubar_deriv hubar'_cont hubar0 hubar1 hubar_mean
  let w : ℝ × ℝ → ℝ := fun p => u p - ubar p.2
  have hw_cont : Continuous w := hu_cont.sub (hubar_cont.comp continuous_snd)
  let wy : ℝ × ℝ → ℝ := fun p => uy p - ubar' p.2
  have hwy_cont : Continuous wy := huy_cont.sub (hubar'_cont.comp continuous_snd)
  have hw_mean_x : ∀ y : ℝ, ∫ x in (0 : ℝ)..1, w (x, y) = 0 := by
    intro y
    dsimp only [w]
    have h1 : IntervalIntegrable (fun x : ℝ => u (x, y)) volume 0 1 :=
      (hu_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun _ : ℝ => ubar y) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const]
    simp [ubar]
  have hwy_mean_x : ∀ y : ℝ, ∫ x in (0 : ℝ)..1, wy (x, y) = 0 := by
    intro y
    dsimp only [wy]
    have h1 : IntervalIntegrable (fun x : ℝ => uy (x, y)) volume 0 1 :=
      (huy_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun _ : ℝ => ubar' y) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const]
    simp [ubar']
  have hpyth_u : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1, u (x, y) ^ 2) = ubar y ^ 2 + ∫ x in (0 : ℝ)..1, w (x, y) ^ 2 := by
    intro y
    have hpt : (fun x => u (x, y) ^ 2) =
        fun x => ubar y ^ 2 + (2 * ubar y) * w (x, y) + w (x, y) ^ 2 := by
      ext x; dsimp only [w]; ring
    have hw_slice : Continuous (fun x => w (x, y)) :=
      hw_cont.comp (continuous_id.prodMk continuous_const)
    have h1 : IntervalIntegrable (fun _ : ℝ => ubar y ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x : ℝ => (2 * ubar y) * w (x, y)) volume 0 1 :=
      (hw_slice.const_mul (2 * ubar y)).intervalIntegrable 0 1
    have h12 : IntervalIntegrable (fun x : ℝ => ubar y ^ 2 + (2 * ubar y) * w (x, y)) volume 0 1 :=
      h1.add h2
    have h3 : IntervalIntegrable (fun x : ℝ => w (x, y) ^ 2) volume 0 1 :=
      (hw_slice.pow 2).intervalIntegrable 0 1
    rw [hpt, intervalIntegral.integral_add h12 h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hw_mean_x y]
    simp
  have hpyth_uy : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1, uy (x, y) ^ 2) = ubar' y ^ 2 + ∫ x in (0 : ℝ)..1, wy (x, y) ^ 2 := by
    intro y
    have hpt : (fun x => uy (x, y) ^ 2) =
        fun x => ubar' y ^ 2 + (2 * ubar' y) * wy (x, y) + wy (x, y) ^ 2 := by
      ext x; dsimp only [wy]; ring
    have hwy_slice : Continuous (fun x => wy (x, y)) :=
      hwy_cont.comp (continuous_id.prodMk continuous_const)
    have h1 : IntervalIntegrable (fun _ : ℝ => ubar' y ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x : ℝ => (2 * ubar' y) * wy (x, y)) volume 0 1 :=
      (hwy_slice.const_mul (2 * ubar' y)).intervalIntegrable 0 1
    have h12 : IntervalIntegrable (fun x : ℝ => ubar' y ^ 2 + (2 * ubar' y) * wy (x, y)) volume 0 1 :=
      h1.add h2
    have h3 : IntervalIntegrable (fun x : ℝ => wy (x, y) ^ 2) volume 0 1 :=
      (hwy_slice.pow 2).intervalIntegrable 0 1
    rw [hpt, intervalIntegral.integral_add h12 h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hwy_mean_x y]
    simp
  have hwx_poincare : ∀ y : ℝ,
      Real.pi ^ 2 * (∫ x in (0 : ℝ)..1, w (x, y) ^ 2) ≤ ∫ x in (0 : ℝ)..1, ux (x, y) ^ 2 := by
    intro y
    have hderiv_wx : ∀ x : ℝ, HasDerivAt (fun s => w (s, y)) (ux (x, y)) x := fun x => by
      simpa [w] using (hderiv_x x y).sub_const (ubar y)
    have hux_slice : Continuous (fun x => ux (x, y)) :=
      hux_cont.comp (continuous_id.prodMk continuous_const)
    exact neumann_poincare_unit hderiv_wx hux_slice (hw_mean_x y)
  have hwy_poincare : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Real.pi ^ 2 * (∫ y in (0 : ℝ)..1, w (x, y) ^ 2) ≤ ∫ y in (0 : ℝ)..1, wy (x, y) ^ 2 := by
    intro x hx
    have hderiv_wy : ∀ y : ℝ, HasDerivAt (fun s => w (x, s)) (wy (x, y)) y := fun y =>
      (hderiv_y x y).sub (hubar_deriv y)
    have hwy_slice : Continuous (fun y => wy (x, y)) :=
      hwy_cont.comp (continuous_const.prodMk continuous_id)
    have hw0 : w (x, 0) = 0 := by dsimp only [w]; rw [(hbd x hx).1, hubar0, sub_self]
    have hw1 : w (x, 1) = 0 := by dsimp only [w]; rw [(hbd x hx).2, hubar1, sub_self]
    exact dirichlet_poincare_unit hderiv_wy hwy_slice hw0 hw1
  have hcont_Iw : Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..1, w (x, y) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => w (x, y) ^ 2) ((continuous_pow 2).comp (hw_cont.comp continuous_swap))
      (0 : ℝ) 1
  have hcont_Iux : Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..1, ux (x, y) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => ux (x, y) ^ 2) ((continuous_pow 2).comp (hux_cont.comp continuous_swap))
      (0 : ℝ) 1
  have hcont_Iwy_x : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, wy (x, y) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => wy (x, y) ^ 2) ((continuous_pow 2).comp hwy_cont) (0 : ℝ) 1
  have hcont_Iw_x : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, w (x, y) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => w (x, y) ^ 2) ((continuous_pow 2).comp hw_cont) (0 : ℝ) 1
  have hcont_Iwy_y : Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..1, wy (x, y) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => wy (x, y) ^ 2) ((continuous_pow 2).comp (hwy_cont.comp continuous_swap))
      (0 : ℝ) 1
  have hIx : Real.pi ^ 2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, w (x, y) ^ 2) ≤
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ux (x, y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      ((hcont_Iw.const_mul (Real.pi ^ 2)).intervalIntegrable 0 1)
      (hcont_Iux.intervalIntegrable 0 1) (fun y _ => hwx_poincare y)
  have hIy : Real.pi ^ 2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, w (x, y) ^ 2) ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, wy (x, y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      ((hcont_Iw_x.const_mul (Real.pi ^ 2)).intervalIntegrable 0 1)
      (hcont_Iwy_x.intervalIntegrable 0 1) hwy_poincare
  rw [intervalIntegral_swap_unit (F := fun p => w p ^ 2) (hw_cont.pow 2),
    intervalIntegral_swap_unit (F := fun p => wy p ^ 2) (hwy_cont.pow 2)] at hIy
  have hsq_decomp :
      sqNorm u = (∫ y in (0 : ℝ)..1, ubar y ^ 2) +
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, w (x, y) ^ 2 := by
    unfold sqNorm
    rw [intervalIntegral_swap_unit (F := fun p => u p ^ 2) (hu_cont.pow 2)]
    have hpt : (fun y => ∫ x in (0 : ℝ)..1, u (x, y) ^ 2) =
        fun y => ubar y ^ 2 + ∫ x in (0 : ℝ)..1, w (x, y) ^ 2 := funext hpyth_u
    have h1 : IntervalIntegrable (fun y : ℝ => ubar y ^ 2) volume 0 1 :=
      (hubar_cont.pow 2).intervalIntegrable 0 1
    rw [hpt, intervalIntegral.integral_add h1 (hcont_Iw.intervalIntegrable 0 1)]
  have henergy_decomp :
      energy u = (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ux (x, y) ^ 2) +
        ((∫ y in (0 : ℝ)..1, ubar' y ^ 2) +
          ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, wy (x, y) ^ 2) := by
    unfold energy
    change (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (ux (x, y) ^ 2 + uy (x, y) ^ 2)) = _
    rw [intervalIntegral_swap_unit (F := fun p => ux p ^ 2 + uy p ^ 2)
      ((hux_cont.pow 2).add (huy_cont.pow 2))]
    have hinner :
        (fun y => ∫ x in (0 : ℝ)..1, (ux (x, y) ^ 2 + uy (x, y) ^ 2)) =
          fun y => (∫ x in (0 : ℝ)..1, ux (x, y) ^ 2) + ∫ x in (0 : ℝ)..1, uy (x, y) ^ 2 := by
      ext y
      have h1 : IntervalIntegrable (fun x : ℝ => ux (x, y) ^ 2) volume 0 1 :=
        ((hux_cont.comp (continuous_id.prodMk continuous_const)).pow 2).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun x : ℝ => uy (x, y) ^ 2) volume 0 1 :=
        ((huy_cont.comp (continuous_id.prodMk continuous_const)).pow 2).intervalIntegrable 0 1
      exact intervalIntegral.integral_add h1 h2
    have hcont_Iuy : Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..1, uy (x, y) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x => uy (x, y) ^ 2) ((continuous_pow 2).comp (huy_cont.comp continuous_swap))
        (0 : ℝ) 1
    rw [hinner, intervalIntegral.integral_add (hcont_Iux.intervalIntegrable 0 1)
      (hcont_Iuy.intervalIntegrable 0 1)]
    have hpt : (fun y => ∫ x in (0 : ℝ)..1, uy (x, y) ^ 2) =
        fun y => ubar' y ^ 2 + ∫ x in (0 : ℝ)..1, wy (x, y) ^ 2 := funext hpyth_uy
    have h1 : IntervalIntegrable (fun y : ℝ => ubar' y ^ 2) volume 0 1 :=
      (hubar'_cont.pow 2).intervalIntegrable 0 1
    rw [hpt, intervalIntegral.integral_add h1 (hcont_Iwy_y.intervalIntegrable 0 1)]
  have hmain : 2 * Real.pi ^ 2 * sqNorm u ≤ energy u := by
    rw [hsq_decomp, henergy_decomp]
    linarith
  have hpi2 : 0 < 2 * Real.pi ^ 2 := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpi2]
  linarith

private lemma integral_cos_pi_sq :
    ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ 2 = 1 / 2 := by
  let F : ℝ → ℝ := fun t => t / 2 + Real.sin (2 * Real.pi * t) / (4 * Real.pi)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (Real.pi * t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id' t).div_const 2
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_sin (2 * Real.pi * t)).comp (h := fun s => 2 * Real.pi * s) t hlin
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s) / (4 * Real.pi))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi) / (4 * Real.pi)) t :=
      hsin.div_const (4 * Real.pi)
    apply (h1.add h2).congr_deriv
    have hdbl : Real.cos (2 * Real.pi * t) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
    rw [hdbl]
    field_simp [Real.pi_ne_zero]
    ring
  have hcont : Continuous (fun t => Real.cos (Real.pi * t) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp only [F]
  rw [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero]
  norm_num

private lemma integral_sin_pi_sq :
    ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) ^ 2 = 1 / 2 := by
  have hpt : (fun t : ℝ => Real.sin (Real.pi * t) ^ 2) =
      fun t => 1 - Real.cos (Real.pi * t) ^ 2 := by
    ext t
    linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hcos2 : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t) ^ 2) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [hpt, intervalIntegral.integral_sub h1 hcos2,
    intervalIntegral.integral_const, integral_cos_pi_sq]
  norm_num

private lemma integral_cos_pi :
    ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) = 0 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id' t).const_mul Real.pi
    have hsin := (Real.hasDerivAt_sin (Real.pi * t)).comp (h := fun s => Real.pi * s) t hlin
    apply (hsin.div_const Real.pi).congr_deriv
    field_simp [Real.pi_ne_zero]
  have hcont : Continuous (fun t => Real.cos (Real.pi * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  rw [mul_one, mul_zero, Real.sin_pi, Real.sin_zero]
  norm_num

private lemma extremal_admissible : Admissible extremal := by
  refine ⟨?_, ?_, ?_⟩
  · unfold extremal
    exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
  · intro x _
    unfold extremal
    simp [Real.sin_zero, Real.sin_pi]
  · unfold extremal
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      integral_cos_pi, zero_mul]

private lemma extremal_sqNorm : sqNorm extremal = 1 / 4 := by
  unfold sqNorm extremal
  have hpt : ∀ x : ℝ, (fun y : ℝ => (Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) ^ 2) =
      fun y => Real.cos (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2 := by
    intro x; ext y; ring
  simp only [hpt, intervalIntegral.integral_const_mul, integral_sin_pi_sq,
    intervalIntegral.integral_mul_const, integral_cos_pi_sq]
  norm_num

private lemma extremal_energy : energy extremal = Real.pi ^ 2 / 2 := by
  have hc1 : ContDiff ℝ 1 extremal := extremal_admissible.1
  have hfx : ∀ x y : ℝ, fderiv ℝ extremal (x, y) (1, 0) =
      -Real.pi * Real.sin (Real.pi * x) * Real.sin (Real.pi * y) := by
    intro x y
    have h1 : HasDerivAt (fun s : ℝ => extremal (s, y)) (fderiv ℝ extremal (x, y) (1, 0)) x := by
      have hf := (hc1.differentiable one_ne_zero (x, y)).hasFDerivAt
      have hg : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
      exact hf.comp_hasDerivAt x hg
    have h2 : HasDerivAt (fun s : ℝ => extremal (s, y))
        (-Real.pi * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) x := by
      unfold extremal
      have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi x := by
        simpa using (hasDerivAt_id' x).const_mul Real.pi
      have hcos := (Real.hasDerivAt_cos (Real.pi * x)).comp (h := fun s => Real.pi * s) x hlin
      apply (hcos.mul_const (Real.sin (Real.pi * y))).congr_deriv
      ring
    exact h1.unique h2
  have hfy : ∀ x y : ℝ, fderiv ℝ extremal (x, y) (0, 1) =
      Real.pi * Real.cos (Real.pi * x) * Real.cos (Real.pi * y) := by
    intro x y
    have h1 : HasDerivAt (fun s : ℝ => extremal (x, s)) (fderiv ℝ extremal (x, y) (0, 1)) y := by
      have hf := (hc1.differentiable one_ne_zero (x, y)).hasFDerivAt
      have hg : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
      exact hf.comp_hasDerivAt y hg
    have h2 : HasDerivAt (fun s : ℝ => extremal (x, s))
        (Real.pi * Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) y := by
      unfold extremal
      have hlin : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi y := by
        simpa using (hasDerivAt_id' y).const_mul Real.pi
      have hsin := (Real.hasDerivAt_sin (Real.pi * y)).comp (h := fun s => Real.pi * s) y hlin
      apply (hsin.const_mul (Real.cos (Real.pi * x))).congr_deriv
      ring
    exact h1.unique h2
  unfold energy
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1,
        ((fderiv ℝ extremal (x, y) (1, 0)) ^ 2 + (fderiv ℝ extremal (x, y) (0, 1)) ^ 2)) =
        Real.pi ^ 2 / 2 := by
    intro x
    have hpt : (fun y : ℝ =>
        (fderiv ℝ extremal (x, y) (1, 0)) ^ 2 + (fderiv ℝ extremal (x, y) (0, 1)) ^ 2) =
        fun y => (Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) * Real.sin (Real.pi * y) ^ 2 +
          (Real.pi ^ 2 * Real.cos (Real.pi * x) ^ 2) * Real.cos (Real.pi * y) ^ 2 := by
      ext y
      rw [hfx x y, hfy x y]
      ring
    have hsin2 : IntervalIntegrable
        (fun y : ℝ => (Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) * Real.sin (Real.pi * y) ^ 2)
        volume 0 1 :=
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).const_mul
        (Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2)).intervalIntegrable 0 1
    have hcos2 : IntervalIntegrable
        (fun y : ℝ => (Real.pi ^ 2 * Real.cos (Real.pi * x) ^ 2) * Real.cos (Real.pi * y) ^ 2)
        volume 0 1 :=
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).const_mul
        (Real.pi ^ 2 * Real.cos (Real.pi * x) ^ 2)).intervalIntegrable 0 1
    rw [hpt, intervalIntegral.integral_add hsin2 hcos2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_pi_sq, integral_cos_pi_sq]
    have htrig := Real.sin_sq_add_cos_sq (Real.pi * x)
    linear_combination (Real.pi ^ 2 / 2) * htrig
  simp only [hinner, intervalIntegral.integral_const, sub_zero, one_smul]

end OMA.Proof_mo_357028_R1_H1

open OMA.S_mo_357028 OMA.Proof_mo_357028_R1_H1 in
theorem OMA.solution : OMA.R_mo_357028_R1.H1 := by
  refine ⟨fun u hu => poincare_2d hu, fun C hC => ?_⟩
  have h := hC extremal extremal_admissible
  rw [extremal_sqNorm, extremal_energy] at h
  have hpi2 : 0 < 2 * Real.pi ^ 2 := by positivity
  rw [one_div, inv_le_iff_one_le_mul₀' hpi2]
  linarith

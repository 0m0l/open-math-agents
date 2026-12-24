import OMAStatements.S_mo_304308
import Mathlib

open Filter
open scoped Topology

private lemma const_on_Ici_of_deriv_zero {g : ℝ → ℝ}
    (hd : ∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ g r)
    (hz : ∀ r : ℝ, 0 ≤ r → deriv g r = 0) :
    ∀ r : ℝ, 0 ≤ r → g r = g 0 := by
  intro r hr
  have h1 : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (by rw [interior_Ici] at hx; exact le_of_lt hx)).differentiableWithinAt)
      (fun x hx => by rw [hz x (by rw [interior_Ici] at hx; exact le_of_lt hx)])
  have h2 : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (by rw [interior_Ici] at hx; exact le_of_lt hx)).differentiableWithinAt)
      (fun x hx => by rw [hz x (by rw [interior_Ici] at hx; exact le_of_lt hx)])
  exact le_antisymm (h2 (Set.mem_Ici.mpr (le_refl 0)) hr hr)
    (h1 (Set.mem_Ici.mpr (le_refl 0)) hr hr)

private lemma const_on_Ioi_of_deriv_zero {g : ℝ → ℝ}
    (hd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ g r)
    (hz : ∀ r : ℝ, 0 < r → deriv g r = 0) :
    ∀ r s : ℝ, 0 < r → 0 < s → g r = g s := by
  have hmono : MonotoneOn g (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (by rw [interior_Ioi] at hx; exact hx)).differentiableWithinAt)
      (fun x hx => by rw [hz x (by rw [interior_Ioi] at hx; exact hx)])
  have hanti : AntitoneOn g (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (by rw [interior_Ioi] at hx; exact hx)).differentiableWithinAt)
      (fun x hx => by rw [hz x (by rw [interior_Ioi] at hx; exact hx)])
  intro r s hr hs
  rcases le_total r s with h | h
  · exact le_antisymm (hmono hr hs h) (hanti hr hs h)
  · exact le_antisymm (hanti hs hr h) (hmono hs hr h)

theorem OMA.solution : type_of% @OMA.S_mo_304308.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1 & 2. Exact conservation laws and two-sided Gaussian curvature decay.
    intro f R R0 hR0 hf0 hdf0 hR0eq hdf hd2f hdR hReq hfeq
    -- First integral: R(r) * exp(-f(r)) = R0.
    have hcons1 : ∀ r : ℝ, 0 ≤ r → R r * Real.exp (-f r) = R0 := by
      have hd_g : ∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ (fun t => R t * Real.exp (-f t)) r :=
        fun r hr => (hdR r hr).mul ((hdf r hr).neg.exp)
      have hz_g : ∀ r : ℝ, 0 ≤ r → deriv (fun t => R t * Real.exp (-f t)) r = 0 := by
        intro r hr
        have he : HasDerivAt (fun t => Real.exp (-f t)) (Real.exp (-f r) * (-deriv f r)) r :=
          (hdf r hr).hasDerivAt.neg.exp
        have hp : HasDerivAt (fun t => R t * Real.exp (-f t))
            (deriv R r * Real.exp (-f r) + R r * (Real.exp (-f r) * (-deriv f r))) r :=
          (hdR r hr).hasDerivAt.mul he
        rw [hp.deriv, hReq r hr]; ring
      intro r hr
      simpa [hf0, hR0eq] using const_on_Ici_of_deriv_zero hd_g hz_g r hr
    have hR_exp : ∀ r : ℝ, 0 ≤ r → R r = R0 * Real.exp (f r) := by
      intro r hr
      have h := congrArg (· * Real.exp (f r)) (hcons1 r hr)
      simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
      exact h
    have hR_pos : ∀ r : ℝ, 0 ≤ r → 0 < R r := fun r hr => by
      rw [hR_exp r hr]; exact mul_pos hR0 (Real.exp_pos _)
    -- Hamilton's conservation law: R(r) + (f'(r))^2 + f(r) = R0.
    have hcons2 : ∀ r : ℝ, 0 ≤ r → R r + (deriv f r) ^ 2 + f r = R0 := by
      have hd_h : ∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ (fun t => R t + (deriv f t) ^ 2 + f t) r :=
        fun r hr => ((hdR r hr).add ((hd2f r hr).pow 2)).add (hdf r hr)
      have hz_h : ∀ r : ℝ, 0 ≤ r → deriv (fun t => R t + (deriv f t) ^ 2 + f t) r = 0 := by
        intro r hr
        have hsq : HasDerivAt (fun t => (deriv f t) ^ 2) (2 * deriv f r * deriv (deriv f) r) r :=
          ((hd2f r hr).hasDerivAt.pow 2).congr_deriv (by ring)
        have hp : HasDerivAt (fun t => R t + (deriv f t) ^ 2 + f t)
            (deriv R r + 2 * deriv f r * deriv (deriv f) r + deriv f r) r :=
          ((hdR r hr).hasDerivAt.add hsq).add (hdf r hr).hasDerivAt
        rw [hp.deriv, hReq r hr, hfeq r hr]; ring
      intro r hr
      simpa [hf0, hdf0, hR0eq] using const_on_Ici_of_deriv_zero hd_h hz_h r hr
    -- Upper bound: f'' ≤ -1/2 ⇒ f' ≤ -r/2 ⇒ f ≤ -r²/4.
    have hdf_ub : ∀ r : ℝ, 0 ≤ r → deriv f r ≤ -r / 2 := by
      have hanti : AntitoneOn (fun t => deriv f t + t / 2) (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x hx => ((hd2f x hx).add (differentiableAt_id.div_const 2)).continuousAt.continuousWithinAt)
          (fun x hx => ((hd2f x (by rw [interior_Ici] at hx; exact le_of_lt hx)).add (differentiableAt_id.div_const 2)).differentiableWithinAt)
          (fun x hx => by
            have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
            have hd : HasDerivAt (fun t => deriv f t + t / 2) (deriv (deriv f) x + 1 / 2) x :=
              (hd2f x hx0).hasDerivAt.add ((hasDerivAt_id x).div_const 2)
            rw [hd.deriv, hfeq x hx0]; linarith [hR_pos x hx0])
      intro r hr
      have h := hanti (Set.mem_Ici.mpr (le_refl 0)) hr hr
      simp only [hdf0, zero_div, add_zero] at h; linarith
    have hf_ub : ∀ r : ℝ, 0 ≤ r → f r ≤ -r ^ 2 / 4 := by
      have hanti : AntitoneOn (fun t => f t + t ^ 2 / 4) (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x hx => ((hdf x hx).add ((differentiableAt_id.pow 2).div_const 4)).continuousAt.continuousWithinAt)
          (fun x hx => ((hdf x (by rw [interior_Ici] at hx; exact le_of_lt hx)).add ((differentiableAt_id.pow 2).div_const 4)).differentiableWithinAt)
          (fun x hx => by
            have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
            have hd : HasDerivAt (fun t => f t + t ^ 2 / 4) (deriv f x + 2 * x / 4) x :=
              (hdf x hx0).hasDerivAt.add (((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring))
            rw [hd.deriv]; linarith [hdf_ub x hx0])
      intro r hr
      have h := hanti (Set.mem_Ici.mpr (le_refl 0)) hr hr
      simp only [hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at h
      linarith
    -- Since f(r) ≤ 0, R(r) = R0 exp(f(r)) ≤ R0, so f'' ≥ -(1 + R0)/2.
    have hR_ub0 : ∀ r : ℝ, 0 ≤ r → R r ≤ R0 := fun r hr => by
      rw [hR_exp r hr]
      have hf_le0 : f r ≤ 0 := by linarith [hf_ub r hr, sq_nonneg r]
      have he : Real.exp (f r) ≤ 1 := Real.exp_le_one_iff.mpr hf_le0
      nlinarith
    have hdf_lb : ∀ r : ℝ, 0 ≤ r → -(1 + R0) * r / 2 ≤ deriv f r := by
      have hmono : MonotoneOn (fun t => deriv f t + (1 + R0) * t / 2) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x hx => ((hd2f x hx).add ((differentiableAt_id.const_mul (1 + R0)).div_const 2)).continuousAt.continuousWithinAt)
          (fun x hx => ((hd2f x (by rw [interior_Ici] at hx; exact le_of_lt hx)).add ((differentiableAt_id.const_mul (1 + R0)).div_const 2)).differentiableWithinAt)
          (fun x hx => by
            have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
            have hd : HasDerivAt (fun t => deriv f t + (1 + R0) * t / 2) (deriv (deriv f) x + (1 + R0) / 2) x :=
              (hd2f x hx0).hasDerivAt.add ((((hasDerivAt_id x).const_mul (1 + R0)).div_const 2).congr_deriv (by ring))
            rw [hd.deriv, hfeq x hx0]; linarith [hR_ub0 x hx0])
      intro r hr
      have h := hmono (Set.mem_Ici.mpr (le_refl 0)) hr hr
      simp only [hdf0, mul_zero, zero_div, add_zero] at h; linarith
    have hf_lb : ∀ r : ℝ, 0 ≤ r → -(1 + R0) * r ^ 2 / 4 ≤ f r := by
      have hmono : MonotoneOn (fun t => f t + (1 + R0) * t ^ 2 / 4) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x hx => ((hdf x hx).add (((differentiableAt_id.pow 2).const_mul (1 + R0)).div_const 4)).continuousAt.continuousWithinAt)
          (fun x hx => ((hdf x (by rw [interior_Ici] at hx; exact le_of_lt hx)).add (((differentiableAt_id.pow 2).const_mul (1 + R0)).div_const 4)).differentiableWithinAt)
          (fun x hx => by
            have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
            have hd : HasDerivAt (fun t => f t + (1 + R0) * t ^ 2 / 4) (deriv f x + (1 + R0) * (2 * x) / 4) x :=
              (hdf x hx0).hasDerivAt.add ((((hasDerivAt_pow 2 x).const_mul (1 + R0)).div_const 4).congr_deriv (by ring))
            rw [hd.deriv]; linarith [hdf_lb x hx0])
      intro r hr
      have h := hmono (Set.mem_Ici.mpr (le_refl 0)) hr hr
      simp only [hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, add_zero] at h
      linarith
    have hR_bds : ∀ r : ℝ, 0 ≤ r →
        R0 * Real.exp (-(1 + R0) * r ^ 2 / 4) ≤ R r ∧ R r ≤ R0 * Real.exp (-r ^ 2 / 4) := by
      intro r hr
      rw [hR_exp r hr]
      exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hf_lb r hr)) hR0.le,
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hf_ub r hr)) hR0.le⟩
    refine ⟨fun r hr => ⟨hR_exp r hr, hR_pos r hr, hcons2 r hr, hf_lb r hr, hf_ub r hr,
      (hR_bds r hr).1, (hR_bds r hr).2⟩, ?_⟩
    have hsq_top : Tendsto (fun r : ℝ => r ^ 2 / 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have htop_lim : Tendsto (fun r : ℝ => R0 * Real.exp (-r ^ 2 / 4)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq_top).const_mul R0
      simpa [Function.comp_def, neg_div] using h
    exact squeeze_zero'
      (Filter.Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun r hr => (hR_pos r hr).le)
      (Filter.Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun r hr => (hR_bds r hr).2)
      htop_lim
  · -- 3. Warping-function concavity and radial-vs-angular constancy f'/ψ = const.
    intro psi f R hpsi0 hdpsi0 hdpsi hd2psi hpsi_pos hR_nn hK
    have hd2_nonpos : ∀ r : ℝ, 0 < r → deriv (deriv psi) r ≤ 0 := by
      intro r hr
      have h1 := hK r hr
      have h2 := hpsi_pos r hr
      have h3 := hR_nn r hr.le
      have h4 : 0 ≤ -2 * deriv (deriv psi) r := by
        have := (div_nonneg_iff.mp (h1.symm ▸ h3))
        rcases this with ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
      linarith
    have hdpsi_le : ∀ r : ℝ, 0 ≤ r → deriv psi r ≤ 1 := by
      have hanti : AntitoneOn (deriv psi) (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x hx => (hd2psi x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hd2psi x (by rw [interior_Ici] at hx; exact le_of_lt hx)).differentiableWithinAt)
          (fun x hx => hd2_nonpos x (by rw [interior_Ici] at hx; exact hx))
      intro r hr
      simpa [hdpsi0] using hanti (Set.mem_Ici.mpr (le_refl 0)) hr hr
    have hpsi_le : ∀ r : ℝ, 0 ≤ r → psi r ≤ r := by
      have hanti : AntitoneOn (fun t => psi t - t) (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x hx => ((hdpsi x hx).sub differentiableAt_id).continuousAt.continuousWithinAt)
          (fun x hx => ((hdpsi x (by rw [interior_Ici] at hx; exact le_of_lt hx)).sub differentiableAt_id).differentiableWithinAt)
          (fun x hx => by
            have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
            have hd : HasDerivAt (fun t => psi t - t) (deriv psi x - 1) x :=
              (hdpsi x hx0).hasDerivAt.sub (hasDerivAt_id x)
            rw [hd.deriv]; linarith [hdpsi_le x hx0])
      intro r hr
      have h := hanti (Set.mem_Ici.mpr (le_refl 0)) hr hr
      simp only [hpsi0, sub_self] at h; linarith
    refine ⟨fun r hr => ⟨hdpsi_le r hr, hpsi_le r hr⟩, fun hd2f hfeq => ?_⟩
    refine const_on_Ioi_of_deriv_zero
      (fun r hr => (hd2f r hr).div (hdpsi r hr.le) (hpsi_pos r hr).ne')
      (fun r hr => ?_)
    have hd : HasDerivAt (fun t => deriv f t / psi t)
        ((deriv (deriv f) r * psi r - deriv f r * deriv psi r) / psi r ^ 2) r :=
      (hd2f r hr).hasDerivAt.div (hdpsi r hr.le).hasDerivAt (hpsi_pos r hr).ne'
    rw [hd.deriv, hfeq r hr]
    field_simp [(hpsi_pos r hr).ne']; ring
  · -- 4. Conical limit angle α ∈ [1 - B, 1].
    intro psi R B hpsi0 hdpsi0 hB0 hB1 hdpsi hd2psi hR_nn hpsi_eq hcont hint_le
    -- First show ψ ≥ 0? Wait: we only know ψ(0)=0, ψ'(0)=1; prove ψ(r) ≤ r and ψ'(r) ≥ 1 - B on [0, ∞) via bootstrap!
    -- Even cleaner: prove ∀ r ≥ 0, 1 - B ≤ ψ'(r) ∧ ψ'(r) ≤ 1 ∧ 0 ≤ ψ(r) ∧ ψ(r) ≤ r!
    have hboot : ∀ r : ℝ, 0 ≤ r → 0 ≤ psi r ∧ psi r ≤ r ∧ 1 - B ≤ deriv psi r ∧ deriv psi r ≤ 1 := by
      -- First prove on any interval [0, T] where ψ ≥ 0 that ψ' ≥ 1 - B > 0 and ψ ≤ r.
      have hopen : ∀ T : ℝ, 0 ≤ T → (∀ t ∈ Set.Icc 0 T, 0 ≤ psi t) →
          ∀ t ∈ Set.Icc 0 T, psi t ≤ t ∧ 1 - B ≤ deriv psi t ∧ deriv psi t ≤ 1 := by
        intro T hT hnn
        have hd2_np : ∀ t ∈ Set.Icc 0 T, deriv (deriv psi) t ≤ 0 := fun t ht => by
          rw [hpsi_eq t ht.1]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hR_nn t ht.1]) (hnn t ht)
        have hdp_le : ∀ t ∈ Set.Icc 0 T, deriv psi t ≤ 1 := by
          have hanti : AntitoneOn (deriv psi) (Set.Icc 0 T) :=
            antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
              (fun x hx => (hd2psi x hx.1).continuousAt.continuousWithinAt)
              (fun x hx => (hd2psi x (interior_subset hx).1).differentiableWithinAt)
              (fun x hx => hd2_np x (interior_subset hx))
          intro t ht
          simpa [hdpsi0] using hanti ⟨le_refl 0, hT⟩ ht ht.1
        have hp_le : ∀ t ∈ Set.Icc 0 T, psi t ≤ t := by
          have hanti : AntitoneOn (fun s => psi s - s) (Set.Icc 0 T) :=
            antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
              (fun x hx => ((hdpsi x hx.1).sub differentiableAt_id).continuousAt.continuousWithinAt)
              (fun x hx => ((hdpsi x (interior_subset hx).1).sub differentiableAt_id).differentiableWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                have hd : HasDerivAt (fun s => psi s - s) (deriv psi x - 1) x :=
                  (hdpsi x hx'.1).hasDerivAt.sub (hasDerivAt_id x)
                rw [hd.deriv]; linarith [hdp_le x hx'])
          intro t ht
          have h := hanti ⟨le_refl 0, hT⟩ ht ht.1
          simp only [hpsi0, sub_self] at h; linarith
        have hdp_ge : ∀ t ∈ Set.Icc 0 T, 1 - B ≤ deriv psi t := by
          intro t ht
          let Φ : ℝ → ℝ := fun u => deriv psi u + ∫ v in (0 : ℝ)..u, R v / 2 * v
          have hΦ_d : ∀ s ∈ Set.Ioo 0 t, HasDerivAt Φ (deriv (deriv psi) s + R s / 2 * s) s := by
            intro s hs
            have hc_at : ContinuousAt (fun v => R v / 2 * v) s :=
              (hcont t ht.1).continuousAt (Icc_mem_nhds hs.1 hs.2)
            have hi : HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, R v / 2 * v) (R s / 2 * s) s :=
              intervalIntegral.integral_hasDerivAt_right
                ((hcont t ht.1).mono (by rw [Set.uIcc_of_le hs.1.le]; exact Set.Icc_subset_Icc_right hs.2.le) |>.intervalIntegrable)
                (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ((hcont t ht.1).mono Set.Ioo_subset_Icc_self) s hs) hc_at
            exact (hd2psi s hs.1.le).hasDerivAt.add hi
          have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) := by
            refine ContinuousOn.add (fun s hs => (hd2psi s hs.1).continuousAt.continuousWithinAt) ?_
            have hprim := intervalIntegral.continuousOn_primitive_interval
              (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := t)
              ((hcont t ht.1).integrableOn_Icc.mono_set (by rw [Set.uIcc_of_le ht.1]))
            rwa [Set.uIcc_of_le ht.1] at hprim
          have hmono : MonotoneOn Φ (Set.Icc 0 t) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hΦ_cont
              (fun s hs => (hΦ_d s (by rw [interior_Icc] at hs; exact hs)).differentiableAt.differentiableWithinAt)
              (fun s hs => by
                have hs' : s ∈ Set.Ioo 0 t := by rw [interior_Icc] at hs; exact hs
                rw [(hΦ_d s hs').deriv, hpsi_eq s hs'.1.le]
                have hple := hp_le s ⟨hs'.1.le, hs'.2.le.trans ht.2⟩
                nlinarith [hR_nn s hs'.1.le])
          have hge := hmono ⟨le_refl 0, ht.1⟩ ⟨ht.1, le_refl t⟩ ht.1
          simp only [Φ, hdpsi0, intervalIntegral.integral_same, add_zero] at hge
          linarith [hint_le t ht.1]
        exact fun t ht => ⟨hp_le t ht, hdp_ge t ht, hdp_le t ht⟩
      -- Show ∀ r ≥ 0, 0 ≤ ψ(r) by contradiction using first zero of ψ'.
      have hpsi_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ psi r := by
        by_contra hneg
        push Not at hneg
        rcases hneg with ⟨r1, hr1, hr1_neg⟩
        let Z : Set ℝ := {t : ℝ | 0 ≤ t ∧ psi t < 0}
        have hZ_ne : Z.Nonempty := ⟨r1, hr1, hr1_neg⟩
        have hZ_bdd : BddBelow Z := ⟨0, fun _ ht => ht.1⟩
        let T := sInf Z
        have hT_nn : 0 ≤ T := le_csInf hZ_ne fun _ ht => ht.1
        have hpsi_nn_T : ∀ t ∈ Set.Icc 0 T, 0 ≤ psi t := by
          intro t ht
          by_contra hlt; push Not at hlt
          have hmem : t ∈ Z := ⟨ht.1, hlt⟩
          have hle : T ≤ t := csInf_le hZ_bdd hmem
          have ht_eq : t = T := le_antisymm ht.2 hle
          subst ht_eq
          have hposT : 0 < T := lt_of_le_of_ne hT_nn (fun hz => by rw [← hz, hpsi0] at hlt; linarith)
          have hcontT := (hdpsi T hT_nn).continuousAt
          rcases Metric.eventually_nhds_iff.mp (hcontT.tendsto.eventually (Iio_mem_nhds hlt)) with ⟨ε, hε, hb⟩
          let t' := max 0 (T - ε / 2)
          have ht'_lt : t' < T := max_lt hposT (by linarith)
          have ht'_dist : dist t' T < ε := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            linarith [le_max_right (0 : ℝ) (T - ε / 2)]
          have ht'_neg : psi t' < 0 := hb ht'_dist
          linarith [csInf_le hZ_bdd ⟨le_max_left _ _, ht'_neg⟩]
        have hdpT : 1 - B ≤ deriv psi T := (hopen T hT_nn hpsi_nn_T T ⟨hT_nn, le_refl T⟩).2.1
        have hpsiT_nn : 0 ≤ psi T := hpsi_nn_T T ⟨hT_nn, le_refl T⟩
        -- Since ψ'(T) ≥ 1 - B > 0, ψ is strictly increasing near T, so ψ > 0 on (T, T + δ]!
        have hdpT_pos : 0 < deriv psi T := by linarith
        have hev_pos : ∀ᶠ t in 𝓝 T, 0 < deriv psi t :=
          (hd2psi T hT_nn).continuousAt.tendsto.eventually (Ioi_mem_nhds hdpT_pos)
        rcases Metric.eventually_nhds_iff.mp hev_pos with ⟨δ, hδ, hpos_near⟩
        have hinc : MonotoneOn psi (Set.Icc T (T + δ / 2)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc T (T + δ / 2))
            (fun x hx => (hdpsi x (by linarith [hx.1])).continuousAt.continuousWithinAt)
            (fun x hx => (hdpsi x (by have hx' := interior_subset hx; linarith [hx'.1])).differentiableWithinAt)
            (fun x hx => by
              have hx' : x ∈ Set.Ioo T (T + δ / 2) := by rw [interior_Icc] at hx; exact hx
              have hd : dist x T < δ := by
                rw [Real.dist_eq, abs_of_pos (by linarith [hx'.1])]; linarith [hx'.2]
              exact (hpos_near hd).le)
        rcases Real.lt_sInf_add_pos hZ_ne (by linarith : 0 < δ / 2) with ⟨t, htZ, ht_lt⟩
        have ht_ge : T ≤ t := csInf_le hZ_bdd htZ
        have hge : psi T ≤ psi t := hinc ⟨le_refl T, by linarith⟩ ⟨ht_ge, ht_lt.le⟩ ht_ge
        linarith [htZ.2]
      exact fun r hr => ⟨hpsi_nn r hr, (hopen r hr (fun t ht => hpsi_nn t ht.1) r ⟨hr, le_refl r⟩)⟩
    refine ⟨fun r hr => (hboot r hr).2.2, ?_⟩
    have hanti : AntitoneOn (deriv psi) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x hx => (hd2psi x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd2psi x (by rw [interior_Ici] at hx; exact le_of_lt hx)).differentiableWithinAt)
        (fun x hx => by
          have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
          rw [hpsi_eq x hx0]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hR_nn x hx0]) (hboot x hx0).1)
    let alpha : ℝ := sInf (deriv psi '' Set.Ici 0)
    have hbdd : BddBelow (deriv psi '' Set.Ici 0) :=
      ⟨1 - B, by rintro _ ⟨r, hr, rfl⟩; exact (hboot r hr).2.2.1⟩
    have hne : (deriv psi '' Set.Ici 0).Nonempty := ⟨deriv psi 0, 0, Set.mem_Ici.mpr (le_refl 0), rfl⟩
    have ha_ge : 1 - B ≤ alpha := le_csInf hne (by rintro _ ⟨r, hr, rfl⟩; exact (hboot r hr).2.2.1)
    have ha_le : alpha ≤ 1 := by
      have := csInf_le hbdd ⟨0, Set.mem_Ici.mpr (le_refl 0), rfl⟩; linarith [hdpsi0]
    refine ⟨alpha, ha_ge, ha_le, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Real.lt_sInf_add_pos hne hε with ⟨_, ⟨r0, hr0, rfl⟩, hr0_lt⟩
    refine ⟨r0, fun r hr => ?_⟩
    have hr_nn : 0 ≤ r := hr0.trans hr
    have hge : alpha ≤ deriv psi r := csInf_le hbdd ⟨r, hr_nn, rfl⟩
    have hle : deriv psi r ≤ deriv psi r0 := hanti hr0 hr_nn hr
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  · -- 5. Product obstruction ℝ × S²(a).
    intro a ha
    refine ⟨fun r => ⟨rfl, by positivity⟩, ?_⟩
    intro hlim
    have hc : 1 / a ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    exact (by positivity : (0 : ℝ) < 1 / a ^ 2).ne' hc

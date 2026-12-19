import OMAReductions.R_mo_410413_R1

open Set Filter Topology OMA.S_mo_410413

lemma oma_gen (τ d : ℝ → ℝ) (hτ : ∀ s ∈ ray, HasDerivAt τ (d s) s) (hd : ContinuousOn d ray)
    (hpos : ∀ s ∈ ray, 0 < d s) : ∃ (w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
    Convex ℝ (τ '' ray) ∧ clock (τ '' ray) w e ∧ ∀ t ∈ τ '' ray, τ (e t) = t ∧ e t ∈ ray := by
  have hc : ContinuousOn τ ray := fun x hx => (hτ x hx).continuousAt.continuousWithinAt
  have hm : StrictMonoOn τ ray := strictMonoOn_of_deriv_pos (convex_Ioi 0) hc (fun x hx => by
    rw [interior_Ioi] at hx; rw [(hτ x hx).deriv]; exact hpos x hx)
  set J := τ '' ray with hJ
  have hoc : J.OrdConnected := (isPreconnected_Ioi.image τ hc).ordConnected
  have hJo : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have hx' : (0:ℝ) < x := hx
    have h1 : τ (x/2) < τ x := hm (show (0:ℝ) < x/2 by linarith) hx (by linarith)
    have h2 : τ x < τ (x+1) := hm hx (show (0:ℝ) < x+1 by linarith) (by linarith)
    refine Filter.mem_of_superset (Ioo_mem_nhds h1 h2) ?_
    intro z hz
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (show x/2 ≤ x+1 by linarith)
      (hc.mono (fun v hv => show (0:ℝ) < v by linarith [hv.1])) (Ioo_subset_Icc_self hz)
    exact ⟨u, show (0:ℝ) < u by linarith [hu.1], rfl⟩
  let e := Function.invFunOn τ ray
  have he1 : ∀ t ∈ J, e t ∈ ray ∧ τ (e t) = t := fun t ht => Function.invFunOn_pos ht
  have he2 : ∀ x ∈ ray, e (τ x) = x := fun x hx => hm.injOn.leftInvOn_invFunOn hx
  have hem : StrictMonoOn e J := by
    intro a ha b hb hab
    by_contra hh; push Not at hh
    have := hm.monotoneOn (he1 b hb).1 (he1 a ha).1 hh
    rw [(he1 a ha).2, (he1 b hb).2] at this; linarith
  have himg : e '' J = ray := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact (he1 t ht).1
    · intro hx; exact ⟨τ x, ⟨x, hx, rfl⟩, he2 x hx⟩
  have hec : ∀ t ∈ J, ContinuousAt e t := fun t ht =>
    hem.continuousAt_of_image_mem_nhds (hJo.mem_nhds ht)
      (by rw [himg]; exact isOpen_Ioi.mem_nhds (he1 t ht).1)
  let P : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := e, invFun := τ, source := J, target := ray
      map_source' := fun t ht => (he1 t ht).1
      map_target' := fun x hx => ⟨x, hx, rfl⟩
      left_inv' := fun t ht => (he1 t ht).2
      right_inv' := fun x hx => he2 x hx
      open_source := hJo, open_target := isOpen_Ioi
      continuousOn_toFun := fun t ht => (hec t ht).continuousWithinAt
      continuousOn_invFun := hc }
  have hder : ∀ t ∈ J, HasDerivAt e (d (e t))⁻¹ t := fun t ht =>
    HasDerivAt.of_local_left_inverse (hec t ht) (hτ _ (he1 t ht).1) (hpos _ (he1 t ht).1).ne'
      (Filter.mem_of_superset (hJo.mem_nhds ht) (fun y hy => (he1 y hy).2))
  have hwc : ContinuousOn (fun t => (d (e t))⁻¹) J :=
    ContinuousOn.inv₀ (hd.comp (fun t ht => (hec t ht).continuousWithinAt) (fun t ht => (he1 t ht).1))
      (fun t ht => (hpos _ (he1 t ht).1).ne')
  have h1J : τ 1 ∈ J := ⟨1, by norm_num [ray], rfl⟩
  refine ⟨fun t => (d (e t))⁻¹, P, hoc.convex, ⟨rfl, rfl, hwc, fun t ht => ⟨inv_pos.mpr (hpos _ (he1 t ht).1), hder t ht⟩, τ 1, h1J, ?_⟩, fun t ht => ⟨(he1 t ht).2, (he1 t ht).1⟩⟩
  intro t ht
  have hsub := hoc.uIcc_subset h1J ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hder x (hsub hx))
    ((hwc.mono hsub).intervalIntegrable)]
  change e t = e (τ 1) + (e t - e (τ 1)); ring

theorem OMA.solution : OMA.R_mo_410413_R1.H1 := by
  intro g hg
  choose a b ha hb hbpos using hg
  have hga : ∀ s (hs : s ∈ ray), HasDerivAt g (deriv g s) s := fun s hs => by
    have := ha s hs; rwa [this.deriv]
  have hdc : ContinuousOn (deriv g) ray := fun s hs => (hb s hs).continuousAt.continuousWithinAt
  have hdm : StrictMonoOn (deriv g) ray := strictMonoOn_of_deriv_pos (convex_Ioi 0) hdc (fun x hx => by
    rw [interior_Ioi] at hx; rw [(hb x hx).deriv]; exact hbpos x hx)
  by_cases hz : ∃ s₀ ∈ ray, deriv g s₀ = 0
  · obtain ⟨s₀, hs₀, hz0⟩ := hz
    have hs₀' : (0:ℝ) < s₀ := hs₀
    set m := g s₀ with hmdef
    set B := b s₀ hs₀ with hBdef
    have hB : 0 < B := hbpos s₀ hs₀
    set c := Real.sqrt (B/2) with hcdef
    have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc2 : c ^ 2 = B/2 := Real.sq_sqrt (by linarith)
    have hgc : ContinuousOn g ray := fun x hx => (hga x hx).continuousAt.continuousWithinAt
    have hdpos : ∀ s ∈ ray, s₀ < s → 0 < deriv g s := fun s hs h => by
      have := hdm hs₀ hs h; linarith
    have hdneg : ∀ s ∈ ray, s < s₀ → deriv g s < 0 := fun s hs h => by
      have := hdm hs hs₀ h; linarith
    have hgt : ∀ s ∈ ray, s ≠ s₀ → m < g s := by
      intro s hs hne
      have hs' : (0:ℝ) < s := hs
      rcases lt_or_gt_of_ne hne with h | h
      · have := strictAntiOn_of_deriv_neg (convex_Icc s s₀)
          (hgc.mono (fun x hx => show (0:ℝ) < x by linarith [hx.1])) (fun x hx => by
            rw [interior_Icc] at hx
            exact hdneg x (show (0:ℝ) < x by linarith [hx.1]) hx.2)
          (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
        exact this
      · exact strictMonoOn_of_deriv_pos (convex_Icc s₀ s)
          (hgc.mono (fun x hx => show (0:ℝ) < x by linarith [hx.1])) (fun x hx => by
            rw [interior_Icc] at hx
            exact hdpos x (show (0:ℝ) < x by linarith [hx.1]) hx.1)
          (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    let τ : ℝ → ℝ := fun s => if s₀ ≤ s then Real.sqrt (g s - m) else -Real.sqrt (g s - m)
    let d : ℝ → ℝ := fun s => if s = s₀ then c else deriv g s / (2 * τ s)
    have hτ0 : τ s₀ = 0 := by simp [τ, m]
    have hsq : ∀ s ∈ ray, g s = m + (τ s)^2 := by
      intro s hs
      have h0 : 0 ≤ g s - m := by
        by_cases h : s = s₀
        · subst h; simp [m]
        · linarith [hgt s hs h]
      by_cases h : s₀ ≤ s
      · simp only [τ, if_pos h]; rw [Real.sq_sqrt h0]; ring
      · simp only [τ, if_neg h]; rw [neg_sq, Real.sq_sqrt h0]; ring
    have hder1 : ∀ s ∈ ray, s ≠ s₀ → HasDerivAt τ (d s) s ∧ 0 < d s := by
      intro s hs hne
      have hsm : 0 < g s - m := by linarith [hgt s hs hne]
      have hsqp : 0 < Real.sqrt (g s - m) := Real.sqrt_pos.mpr hsm
      have hD := ((hga s hs).sub_const m).sqrt hsm.ne'
      have hdd : d s = deriv g s / (2 * τ s) := by simp [d, hne]
      rcases lt_or_gt_of_ne hne with h | h
      · have hτs : τ s = -Real.sqrt (g s - m) := by simp [τ, not_le.mpr h]
        have hev : (fun x => -Real.sqrt (g x - m)) =ᶠ[𝓝 s] τ := by
          filter_upwards [Iio_mem_nhds h] with x hx
          simp [τ, not_le.mpr (show x < s₀ from hx)]
        refine ⟨?_, ?_⟩
        · rw [hdd, hτs, mul_neg, div_neg]; exact hD.neg.congr_of_eventuallyEq hev.symm
        · rw [hdd, hτs]
          exact div_pos_iff.mpr (Or.inr ⟨hdneg s hs h, by linarith⟩)
      · have hτs : τ s = Real.sqrt (g s - m) := by simp [τ, h.le]
        have hev : (fun x => Real.sqrt (g x - m)) =ᶠ[𝓝 s] τ := by
          filter_upwards [Ioi_mem_nhds h] with x hx
          simp [τ, (show s₀ < x from hx).le]
        refine ⟨?_, ?_⟩
        · rw [hdd, hτs]; exact hD.congr_of_eventuallyEq hev.symm
        · rw [hdd, hτs]; exact div_pos (hdpos s hs h) (by linarith)
    have hrayN : ray ∈ 𝓝[≠] s₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs₀)
    have hneN : ∀ᶠ x in 𝓝[≠] s₀, x ≠ s₀ := self_mem_nhdsWithin
    have hsl : Tendsto (fun x => deriv g x / (x - s₀)) (𝓝[≠] s₀) (𝓝 B) := by
      have := hasDerivAt_iff_tendsto_slope.mp (hb s₀ hs₀)
      refine this.congr (fun x => ?_)
      rw [slope_def_field, hz0, sub_zero]
    have hQ : Tendsto (fun x => (g x - m) / ((x - s₀) * (x - s₀))) (𝓝[≠] s₀) (𝓝 (B/2)) := by
      apply HasDerivAt.lhopital_zero_nhdsNE (f' := deriv g) (g' := fun x => 1 * (x - s₀) + (x - s₀) * 1)
      · filter_upwards [hrayN] with x hx using (hga x hx).sub_const m
      · exact Filter.Eventually.of_forall (fun x =>
          ((hasDerivAt_id x).sub_const s₀).mul ((hasDerivAt_id x).sub_const s₀))
      · filter_upwards [hneN] with x hx
        have : x - s₀ ≠ 0 := sub_ne_zero.mpr hx
        intro h; apply this; linarith
      · have : Tendsto (fun x => g x - m) (𝓝 s₀) (𝓝 (g s₀ - m)) :=
          ((hga s₀ hs₀).continuousAt.tendsto).sub_const m
        simp only [m, sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · have : Tendsto (fun x : ℝ => (x - s₀) * (x - s₀)) (𝓝 s₀) (𝓝 ((s₀ - s₀) * (s₀ - s₀))) :=
          ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).tendsto s₀
        simp only [sub_self, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · refine (hsl.div_const 2).congr' ?_
        filter_upwards [hneN] with x hx
        have : x - s₀ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    have hR : Tendsto (fun x => τ x / (x - s₀)) (𝓝[≠] s₀) (𝓝 c) := by
      refine ((Real.continuous_sqrt.tendsto _).comp hQ).congr' ?_
      filter_upwards [hneN] with x hx
      simp only [Function.comp]
      rw [Real.sqrt_div' _ (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
      rcases lt_or_gt_of_ne hx with h | h
      · simp only [τ, if_neg (not_le.mpr h)]
        rw [abs_of_neg (sub_neg.mpr h), div_neg, neg_div]
      · simp only [τ, if_pos h.le]
        rw [abs_of_pos (sub_pos.mpr h)]
    have hd0 : d s₀ = c := by simp [d]
    have hτs₀ : HasDerivAt τ (d s₀) s₀ := by
      rw [hd0, hasDerivAt_iff_tendsto_slope]
      refine hR.congr (fun x => ?_)
      rw [slope_def_field, hτ0, sub_zero]
    have hτ' : ∀ s ∈ ray, HasDerivAt τ (d s) s := fun s hs => by
      by_cases h : s = s₀
      · subst h; exact hτs₀
      · exact (hder1 s hs h).1
    have hdp : ∀ s ∈ ray, 0 < d s := fun s hs => by
      by_cases h : s = s₀
      · subst h; rw [hd0]; exact hc
      · exact (hder1 s hs h).2
    have hdc' : ContinuousOn d ray := by
      intro s hs
      apply ContinuousAt.continuousWithinAt
      by_cases h : s = s₀
      · rw [h]
        apply continuousWithinAt_compl_self.mp
        show Tendsto d (𝓝[≠] s₀) (𝓝 (d s₀))
        rw [hd0]
        have hlim := hsl.div ((hR.const_mul 2)) (by positivity)
        have hBc : B / (2 * c) = c := by
          rw [div_eq_iff (by positivity)]; nlinarith
        rw [hBc] at hlim
        refine hlim.congr' ?_
        filter_upwards [hneN, hrayN] with x hx hxr
        have : x - s₀ ≠ 0 := sub_ne_zero.mpr hx
        have hτx : τ x ≠ 0 := by
          intro h0
          have := hgt x hxr hx
          have := hsq x hxr; rw [h0] at this; linarith
        simp only [d, if_neg hx, Pi.div_apply]
        field_simp
      · have hτc : ContinuousAt τ s := (hder1 s hs h).1.continuousAt
        have hτn : τ s ≠ 0 := by
          intro h0
          have := hgt s hs h
          have := hsq s hs; rw [h0] at this; linarith
        have : ContinuousAt (fun x => deriv g x / (2 * τ x)) s :=
          ((hb s hs).continuousAt).div (hτc.const_mul 2) (by positivity)
        refine this.congr ?_
        filter_upwards [eventually_ne_nhds h] with x hx
        simp [d, hx]
    obtain ⟨w, e, hcv, hcl, hinv⟩ := oma_gen τ d hτ' hdc' hdp
    refine ⟨_, w, e, hcv, hcl, Or.inr (Or.inr ⟨⟨s₀, hs₀, hτ0⟩, m, fun t ht => ?_⟩)⟩
    simp only [Function.comp]
    rw [hsq _ (hinv t ht).2, (hinv t ht).1]
  · push Not at hz
    by_cases hp : ∀ s ∈ ray, 0 < deriv g s
    · obtain ⟨w, e, hc, hcl, hinv⟩ := oma_gen g (deriv g) hga hdc hp
      exact ⟨_, w, e, hc, hcl, Or.inl fun t ht => (hinv t ht).1⟩
    · have hn : ∀ s ∈ ray, 0 < -deriv g s := by
        push Not at hp
        obtain ⟨u, hu, hu'⟩ := hp
        intro s hs
        by_contra hh; push Not at hh
        have hsu : 0 ≤ deriv g s := by linarith
        have := isPreconnected_Ioi.intermediate_value hu hs hdc ⟨hu', hsu⟩
        obtain ⟨r, hr, hr'⟩ := this
        exact hz r hr hr'
      obtain ⟨w, e, hc, hcl, hinv⟩ := oma_gen (fun s => -g s) (fun s => -deriv g s)
        (fun s hs => (hga s hs).neg) hdc.neg hn
      refine ⟨_, w, e, hc, hcl, Or.inr (Or.inl fun t ht => ?_)⟩
      have := (hinv t ht).1; simp only [Function.comp]; linarith

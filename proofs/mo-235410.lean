import OMAStatements.S_mo_235410

open OMA.S_mo_235410
open Set MeasureTheory Filter Topology Real

namespace OMA.P_mo_235410

lemma hda_congr {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt g g' x) (hf : ∀ y, f y = g y)
    (hd : f' = g') : HasDerivAt f f' x := by
  have : f = g := funext hf
  rw [this, hd]; exact h

-- Section 1: Basic periodic and calculus helpers

lemma periodic_zsmul {f : ℝ → ℝ} {P : ℝ} (hf : Function.Periodic f P) (k : ℤ) (x : ℝ) :
    f (x + (k : ℝ) * P) = f x := by
  have h := hf.int_mul k x
  simpa [mul_comm] using h

lemma periodic_comp {f : ℝ → ℝ} {P : ℝ} (hf : Function.Periodic f P) (φ : ℝ → ℝ) :
    Function.Periodic (fun x => φ (f x)) P := fun x => congrArg φ (hf x)

lemma periodic_comp2 {f₁ f₂ : ℝ → ℝ} {P : ℝ} (hf₁ : Function.Periodic f₁ P) (hf₂ : Function.Periodic f₂ P)
    (φ : ℝ → ℝ → ℝ) : Function.Periodic (fun x => φ (f₁ x) (f₂ x)) P :=
  fun x => by dsimp only; rw [hf₁ x, hf₂ x]

lemma periodic_comp3 {f₁ f₂ f₃ : ℝ → ℝ} {P : ℝ}
    (hf₁ : Function.Periodic f₁ P) (hf₂ : Function.Periodic f₂ P) (hf₃ : Function.Periodic f₃ P)
    (φ : ℝ → ℝ → ℝ → ℝ) : Function.Periodic (fun x => φ (f₁ x) (f₂ x) (f₃ x)) P :=
  fun x => by dsimp only; rw [hf₁ x, hf₂ x, hf₃ x]

lemma periodic_deriv {f : ℝ → ℝ} {P : ℝ} (hf : Function.Periodic f P) :
    Function.Periodic (deriv f) P := by
  intro x
  have h : (fun y => f (y + P)) = f := funext hf
  have h1 : deriv (fun y => f (y + P)) x = deriv f (x + P) := by
    simpa using (deriv_comp_add_const f P x)
  rw [← h1, h]

lemma periodic_exists_bound {f : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hcont : Continuous f) (hper : Function.Periodic f P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |f x| ≤ M := by
  have hcomp : IsCompact (Icc (0 : ℝ) P) := isCompact_Icc
  have hne : (Icc (0 : ℝ) P).Nonempty := ⟨0, left_mem_Icc.mpr hP.le⟩
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne hcont.abs.continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun x => ?_⟩
  let k : ℤ := ⌊x / P⌋
  have h1 : 0 ≤ x - (k : ℝ) * P := by
    have hk : (k : ℝ) ≤ x / P := Int.floor_le (x / P)
    have := (le_div_iff₀ hP).mp hk
    linarith
  have h2 : x - (k : ℝ) * P ≤ P := by
    have hk : x / P < (k : ℝ) + 1 := Int.lt_floor_add_one (x / P)
    have := (div_lt_iff₀ hP).mp hk
    linarith
  have heq : f (x - (k : ℝ) * P) = f x := by
    have := periodic_zsmul hper (-k) x
    simpa [sub_eq_add_neg] using this
  rw [← heq]
  exact hx₀ ⟨h1, h2⟩

lemma periodic_param_uniformContinuous {f : ℝ → ℝ → ℝ} {P T : ℝ} (hP : 0 < P) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f x t) P) :
    UniformContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hcomp : IsCompact (Icc (-P) (2 * P) ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (-P) (2 * P) ×ˢ Icc (0 : ℝ) T ⊆ univ ×ˢ Icc (0 : ℝ) T :=
    Set.prod_mono (subset_univ _) Subset.rfl
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (-P) (2 * P) ×ˢ Icc 0 T) :=
    hcomp.uniformContinuousOn_of_continuous (hcont.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc ε hε
  refine ⟨min δ P, lt_min hδ hP, fun p hp q hq hpq => ?_⟩
  let k : ℤ := ⌊p.1 / P⌋
  let p' : ℝ × ℝ := (p.1 - (k : ℝ) * P, p.2)
  let q' : ℝ × ℝ := (q.1 - (k : ℝ) * P, q.2)
  have hp1_0 : 0 ≤ p'.1 := by
    have hk := (le_div_iff₀ hP).mp (Int.floor_le (p.1 / P))
    linarith
  have hp1_P : p'.1 ≤ P := by
    have hk := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (p.1 / P))
    linarith
  have hdx : dist p'.1 q'.1 = dist p.1 q.1 := by
    simp only [p', q', Real.dist_eq]; ring_nf
  have hdpq : dist p' q' = dist p q := by
    simp only [Prod.dist_eq, hdx]; rfl
  have hdxP : |p'.1 - q'.1| < P := by
    rw [← Real.dist_eq, hdx]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hpq (min_le_right _ _))
  have hq1_1 : -P ≤ q'.1 := by linarith [(abs_lt.mp hdxP).2]
  have hq1_2 : q'.1 ≤ 2 * P := by linarith [(abs_lt.mp hdxP).1]
  have hfp : f p'.1 p'.2 = f p.1 p.2 := by
    have := periodic_zsmul (hper p.2 hp.2) (-k) p.1
    simpa [p', sub_eq_add_neg] using this
  have hfq : f q'.1 q'.2 = f q.1 q.2 := by
    have := periodic_zsmul (hper q.2 hq.2) (-k) q.1
    simpa [q', sub_eq_add_neg] using this
  rw [← hfp, ← hfq]
  exact hδf p' ⟨⟨by linarith, by linarith⟩, hp.2⟩ q' ⟨⟨hq1_1, hq1_2⟩, hq.2⟩
    (hdpq.symm ▸ lt_of_lt_of_le hpq (min_le_left _ _))

lemma periodic_param_exists_bound {f : ℝ → ℝ → ℝ} {P T : ℝ} (hP : 0 < P) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hper : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f x t) P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |f x t| ≤ M := by
  have hcomp : IsCompact (Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) T).Nonempty :=
    ⟨(0, 0), ⟨left_mem_Icc.mpr hP.le, left_mem_Icc.mpr hT⟩⟩
  have hsub : Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) T ⊆ univ ×ˢ Icc (0 : ℝ) T :=
    Set.prod_mono (subset_univ _) Subset.rfl
  obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn hne (hcont.mono hsub).abs
  refine ⟨|f p₀.1 p₀.2|, abs_nonneg _, fun x t ht => ?_⟩
  let k : ℤ := ⌊x / P⌋
  have h1 : 0 ≤ x - (k : ℝ) * P := by
    have := (le_div_iff₀ hP).mp (Int.floor_le (x / P)); linarith
  have h2 : x - (k : ℝ) * P ≤ P := by
    have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / P)); linarith
  have heq : f (x - (k : ℝ) * P) t = f x t := by
    have := periodic_zsmul (hper t ht) (-k) x
    simpa [sub_eq_add_neg] using this
  rw [← heq]
  exact hp₀ (show ((x - (k : ℝ) * P, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) P ×ˢ Icc (0 : ℝ) T from ⟨⟨h1, h2⟩, ht⟩)

lemma hasDerivAt_ite_le {f g f' g' : ℝ → ℝ} {a x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hg : HasDerivAt g (g' x) x)
    (hval : f a = g a) (hder : f' a = g' a) :
    HasDerivAt (fun y => if y ≤ a then f y else g y) (if x ≤ a then f' x else g' x) x := by
  by_cases hlt : x < a
  · have hev : (fun y => if y ≤ a then f y else g y) =ᶠ[𝓝 x] f := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      have hy' : y < a := hy
      simp [hy'.le]
    rw [if_pos (le_of_lt hlt)]
    exact hf.congr_of_eventuallyEq hev
  · by_cases hgt : a < x
    · have hev : (fun y => if y ≤ a then f y else g y) =ᶠ[𝓝 x] g := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        have hy' : a < y := hy
        simp [not_le.mpr hy']
      rw [if_neg (not_le.mpr hgt)]
      exact hg.congr_of_eventuallyEq hev
    · have hxa : x = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hxa
      rw [if_pos le_rfl]
      have h1 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Iic x) x := by
        refine hf.hasDerivWithinAt.congr (fun y hy => ?_) (by simp)
        simp [Set.mem_Iic.mp hy]
      have h2 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) (f' x) (Ici x) x := by
        rw [hder]
        refine hg.hasDerivWithinAt.congr (fun y hy => ?_) (by simp [hval])
        by_cases hyx : y ≤ x
        · have : y = x := le_antisymm hyx (Set.mem_Ici.mp hy)
          simp [this, hval]
        · simp [hyx]
      have h3 := h1.union h2
      rw [Iic_union_Ici] at h3
      exact h3.hasDerivAt Filter.univ_mem

lemma hasDerivAt_ite_le' {f g : ℝ → ℝ} {a x df dg : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x)
    (hval : f a = g a) (hder : x = a → df = dg) :
    HasDerivAt (fun y => if y ≤ a then f y else g y) (if x ≤ a then df else dg) x := by
  rcases lt_trichotomy x a with hlt | heq | hgt
  · have hev : (fun y => if y ≤ a then f y else g y) =ᶠ[𝓝 x] f := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      have hy' : y < a := hy
      simp [hy'.le]
    rw [if_pos hlt.le]
    exact hf.congr_of_eventuallyEq hev
  · have h := hasDerivAt_ite_le (f := f) (g := g) (f' := fun _ => df) (g' := fun _ => dg)
      (a := a) (x := x) hf hg hval (hder heq)
    exact h
  · have hev : (fun y => if y ≤ a then f y else g y) =ᶠ[𝓝 x] g := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      have hy' : a < y := hy
      simp [not_le.mpr hy']
    rw [if_neg (not_le.mpr hgt)]
    exact hg.congr_of_eventuallyEq hev

lemma tri_mem {t T θ : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (0 ≤ t * θ ∧ t * θ ≤ T) ∧ 0 ≤ t * (1 - θ) := by
  refine ⟨⟨mul_nonneg ht0 h0, ?_⟩, mul_nonneg ht0 (by linarith)⟩
  nlinarith [mul_nonneg ht0 (sub_nonneg.mpr h1)]

lemma tri_mem' {t T θ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    (0 ≤ t * θ ∧ t * θ ≤ T) ∧ 0 < t * (1 - θ) := by
  refine ⟨⟨mul_nonneg ht0.le h0, ?_⟩, mul_pos ht0 (by linarith)⟩
  nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr h1.le)]

lemma slope_flip (a b t τ : ℝ) (h : τ ≠ t) : (a - b) / (τ - t) = (t - τ)⁻¹ * (b - a) := by
  have h1 : τ - t ≠ 0 := sub_ne_zero.mpr h
  have h2 : t - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [div_eq_iff h1, mul_comm, ← mul_assoc, show (τ - t) * (t - τ)⁻¹ = -1 from by
    rw [← neg_sub t τ, neg_mul, mul_inv_cancel₀ h2]]
  ring

lemma lipschitz_of_hasDerivAt_bound {f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ C) (x y : ℝ) :
    |f x - f y| ≤ C * |x - y| := by
  have hlip : LipschitzWith ⟨C, hC⟩ f :=
    lipschitzWith_of_nnnorm_deriv_le (fun z => (hd z).differentiableAt) (fun z => by
      refine NNReal.coe_le_coe.mp ?_
      rw [coe_nnnorm, Real.norm_eq_abs, (hd z).deriv]
      exact hb z)
  have := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at this
  exact this

lemma isLocalMax_deriv_deriv_nonpos {f f' f'' : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax f x₀)
    (hd1 : ∀ x, HasDerivAt f (f' x) x)
    (hd2 : HasDerivAt f' (f'' x₀) x₀) :
    f'' x₀ ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  have hf'0 : f' x₀ = 0 := by
    rw [← (hd1 x₀).deriv]
    exact hmax.deriv_eq_zero
  have htend := hd2.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (f' (x₀ + t) - f' x₀) / t := by
    have := htend.eventually (Ioi_mem_nhds hpos)
    filter_upwards [this] with t ht
    simpa [smul_eq_mul, inv_mul_eq_div] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, h1⟩ := hev
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨δ₂, hδ₂, h2⟩ := hmax
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δ₁ δ₂ / 2 := ⟨_, rfl⟩
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hpos' : ∀ t ∈ Ioc x₀ (x₀ + δ), 0 < f' t := by
    intro t ⟨ht1, ht2⟩
    have hts : t - x₀ ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht1)]
      linarith [min_le_left δ₁ δ₂, hδdef]
    have hq := h1 hts (sub_pos.mpr ht1)
    rw [add_sub_cancel, hf'0, sub_zero] at hq
    exact (div_pos_iff_of_pos_right (sub_pos.mpr ht1)).mp hq
  have hmvt : ∃ c ∈ Ioo x₀ (x₀ + δ), f' c = (f (x₀ + δ) - f x₀) / ((x₀ + δ) - x₀) := by
    have hcont : ContinuousOn f (Icc x₀ (x₀ + δ)) :=
      fun x _ => (hd1 x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Ioo x₀ (x₀ + δ), HasDerivAt f (f' x) x := fun x _ => hd1 x
    exact exists_hasDerivAt_eq_slope f f' (by linarith) hcont hdiff
  obtain ⟨c, hc, hfc⟩ := hmvt
  have hfc_pos : 0 < f' c := hpos' c ⟨hc.1, hc.2.le⟩
  rw [hfc, add_sub_cancel_left] at hfc_pos
  have hfx_lt : f x₀ < f (x₀ + δ) := by
    have := (div_pos_iff_of_pos_right hδ).mp hfc_pos
    linarith
  have hmem : dist (x₀ + δ) x₀ < δ₂ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    linarith [min_le_right δ₁ δ₂, hδdef]
  have hle : f (x₀ + δ) ≤ f x₀ := h2 hmem
  linarith

lemma hasDerivAt_nonneg_of_isMaxOn_Icc {f : ℝ → ℝ} {f' a b t₀ : ℝ}
    (ht0 : a < t₀) (htb : t₀ ≤ b)
    (hmax : ∀ t ∈ Icc a b, f t ≤ f t₀)
    (hd : HasDerivAt f f' t₀) :
    0 ≤ f' := by
  have htend := hd.tendsto_slope_zero_left
  have hle : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 ≤ s⁻¹ • (f (t₀ + s) - f t₀) := by
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ht0)] with s ⟨hs1, hs2⟩
    have hmem : t₀ + s ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hdiff : f (t₀ + s) - f t₀ ≤ 0 := sub_nonpos.mpr (hmax _ hmem)
    rw [smul_eq_mul, inv_mul_eq_div]
    exact div_nonneg_of_nonpos hdiff hs2.le
  exact ge_of_tendsto htend hle

-- Section 2: Smooth cutoff function psi

noncomputable def eta (t : ℝ) : ℝ := t - (5 / 2 : ℝ) * t ^ 4 + 3 * t ^ 5 - t ^ 6
noncomputable def eta1 (t : ℝ) : ℝ := 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5
noncomputable def eta2 (t : ℝ) : ℝ := -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4
noncomputable def eta3 (t : ℝ) : ℝ := -60 * t + 180 * t ^ 2 - 120 * t ^ 3

lemma hasDerivAt_eta (t : ℝ) : HasDerivAt eta (eta1 t) t := by
  unfold eta eta1
  have h := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 4 t).const_mul (5 / 2 : ℝ))).add
    ((hasDerivAt_pow 5 t).const_mul 3)).sub (hasDerivAt_pow 6 t))
  refine hda_congr h (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)

lemma hasDerivAt_eta1 (t : ℝ) : HasDerivAt eta1 (eta2 t) t := by
  unfold eta1 eta2
  have h := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 3 t).const_mul 10)).add
    ((hasDerivAt_pow 4 t).const_mul 15)).sub ((hasDerivAt_pow 5 t).const_mul 6))
  refine hda_congr h (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)

lemma hasDerivAt_eta2 (t : ℝ) : HasDerivAt eta2 (eta3 t) t := by
  unfold eta2 eta3
  have h := ((((hasDerivAt_pow 2 t).const_mul (-30 : ℝ)).add
    ((hasDerivAt_pow 3 t).const_mul 60)).sub ((hasDerivAt_pow 4 t).const_mul 30))
  refine hda_congr h (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)

noncomputable def chi (R z : ℝ) : ℝ :=
  if z ≤ -R - 1 then -R - 1 / 2
  else if z ≤ -R then -R - eta (-R - z)
  else if z ≤ R then z
  else if z ≤ R + 1 then R + eta (z - R)
  else R + 1 / 2

noncomputable def chi1 (R z : ℝ) : ℝ :=
  if z ≤ -R - 1 then 0
  else if z ≤ -R then eta1 (-R - z)
  else if z ≤ R then 1
  else if z ≤ R + 1 then eta1 (z - R)
  else 0

noncomputable def chi2 (R z : ℝ) : ℝ :=
  if z ≤ -R - 1 then 0
  else if z ≤ -R then -eta2 (-R - z)
  else if z ≤ R then 0
  else if z ≤ R + 1 then eta2 (z - R)
  else 0

noncomputable def chi3 (R z : ℝ) : ℝ :=
  if z ≤ -R - 1 then 0
  else if z ≤ -R then eta3 (-R - z)
  else if z ≤ R then 0
  else if z ≤ R + 1 then eta3 (z - R)
  else 0

lemma hasDerivAt_chi {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivAt (chi R) (chi1 R z) z := by
  have hA : ∀ x, HasDerivAt (fun y => R + eta (y - R)) (eta1 (x - R)) x := fun x => by
    have h1 := ((hasDerivAt_eta (x - R)).comp x ((hasDerivAt_id x).sub_const R)).const_add R
    simpa using h1
  have hB : ∀ x, HasDerivAt (fun y => -R - eta (-R - y)) (eta1 (-R - x)) x := fun x => by
    have h1 := ((hasDerivAt_eta (-R - x)).comp x ((hasDerivAt_const x (-R)).sub (hasDerivAt_id x)))
    have h2 := (hasDerivAt_const x (-R)).sub h1
    refine hda_congr h2 (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have h4 : ∀ x, HasDerivAt
      (fun y => if y ≤ R + 1 then R + eta (y - R) else R + 1 / 2)
      (if x ≤ R + 1 then eta1 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hA x) (hasDerivAt_const x _) ?_ ?_
    · first | (simp only [eta]; ring) | (norm_num [eta]) | simp [eta]
    · intro hx; (try rw [hx]); first | (simp only [eta1]; ring) | (norm_num [eta1]) | simp [eta1]
  have h3 : ∀ x, HasDerivAt
      (fun y => if y ≤ R then y else if y ≤ R + 1 then R + eta (y - R) else R + 1 / 2)
      (if x ≤ R then 1 else if x ≤ R + 1 then eta1 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hasDerivAt_id x) (h4 x) ?_ ?_
    · rw [if_pos (by linarith)]; simp [eta]
    · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta1]
  have h2 : ∀ x, HasDerivAt
      (fun y => if y ≤ -R then -R - eta (-R - y)
        else if y ≤ R then y else if y ≤ R + 1 then R + eta (y - R) else R + 1 / 2)
      (if x ≤ -R then eta1 (-R - x)
        else if x ≤ R then 1 else if x ≤ R + 1 then eta1 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hB x) (h3 x) ?_ ?_
    · rw [if_pos (by linarith)]; simp [eta]
    · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta1]
  refine hasDerivAt_ite_le' (hasDerivAt_const z _) (h2 z) ?_ ?_
  · rw [if_pos (by linarith)]; simp [eta]; ring
  · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta1]; ring

lemma hasDerivAt_chi1 {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivAt (chi1 R) (chi2 R z) z := by
  have hA : ∀ x, HasDerivAt (fun y => eta1 (y - R)) (eta2 (x - R)) x := fun x => by
    have h1 := (hasDerivAt_eta1 (x - R)).comp x ((hasDerivAt_id x).sub_const R)
    refine hda_congr h1 (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have hB : ∀ x, HasDerivAt (fun y => eta1 (-R - y)) (-eta2 (-R - x)) x := fun x => by
    have h1 := (hasDerivAt_eta1 (-R - x)).comp x ((hasDerivAt_const x (-R)).sub (hasDerivAt_id x))
    refine hda_congr h1 (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have h4 : ∀ x, HasDerivAt
      (fun y => if y ≤ R + 1 then eta1 (y - R) else 0)
      (if x ≤ R + 1 then eta2 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hA x) (hasDerivAt_const x _) ?_ ?_
    · first | (simp only [eta1]; ring) | (norm_num [eta1]) | simp [eta1]
    · intro hx; (try rw [hx]); first | (simp only [eta2]; ring) | (norm_num [eta2]) | simp [eta2]
  have h3 : ∀ x, HasDerivAt
      (fun y => if y ≤ R then 1 else if y ≤ R + 1 then eta1 (y - R) else 0)
      (if x ≤ R then 0 else if x ≤ R + 1 then eta2 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hasDerivAt_const x _) (h4 x) ?_ ?_
    · rw [if_pos (by linarith)]; simp [eta1]
    · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta2]
  have h2 : ∀ x, HasDerivAt
      (fun y => if y ≤ -R then eta1 (-R - y)
        else if y ≤ R then 1 else if y ≤ R + 1 then eta1 (y - R) else 0)
      (if x ≤ -R then -eta2 (-R - x)
        else if x ≤ R then 0 else if x ≤ R + 1 then eta2 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hB x) (h3 x) ?_ ?_
    · rw [if_pos (by linarith)]; simp [eta1]
    · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta2]
  refine hasDerivAt_ite_le' (hasDerivAt_const z _) (h2 z) ?_ ?_
  · rw [if_pos (by linarith)]; simp [eta1]; ring
  · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta2]; ring

lemma hasDerivAt_chi2 {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivAt (chi2 R) (chi3 R z) z := by
  have hA : ∀ x, HasDerivAt (fun y => eta2 (y - R)) (eta3 (x - R)) x := fun x => by
    have h1 := (hasDerivAt_eta2 (x - R)).comp x ((hasDerivAt_id x).sub_const R)
    refine hda_congr h1 (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have hB : ∀ x, HasDerivAt (fun y => -eta2 (-R - y)) (eta3 (-R - x)) x := fun x => by
    have h1 := ((hasDerivAt_eta2 (-R - x)).comp x ((hasDerivAt_const x (-R)).sub (hasDerivAt_id x))).neg
    refine hda_congr h1 (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have h4 : ∀ x, HasDerivAt
      (fun y => if y ≤ R + 1 then eta2 (y - R) else 0)
      (if x ≤ R + 1 then eta3 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hA x) (hasDerivAt_const x _) ?_ ?_
    · first | (simp only [eta2]; ring) | (norm_num [eta2]) | simp [eta2]
    · intro hx; (try rw [hx]); first | (simp only [eta3]; ring) | (norm_num [eta3]) | simp [eta3]
  have h3 : ∀ x, HasDerivAt
      (fun y => if y ≤ R then 0 else if y ≤ R + 1 then eta2 (y - R) else 0)
      (if x ≤ R then 0 else if x ≤ R + 1 then eta3 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hasDerivAt_const x _) (h4 x) ?_ ?_
    · rw [if_pos (by linarith)]; simp [eta2]
    · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta3]
  have h2 : ∀ x, HasDerivAt
      (fun y => if y ≤ -R then -eta2 (-R - y)
        else if y ≤ R then 0 else if y ≤ R + 1 then eta2 (y - R) else 0)
      (if x ≤ -R then eta3 (-R - x)
        else if x ≤ R then 0 else if x ≤ R + 1 then eta3 (x - R) else 0) x := fun x => by
    refine hasDerivAt_ite_le' (hB x) (h3 x) ?_ ?_
    · rw [if_pos (by linarith)]; simp [eta2]
    · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta3]
  refine hasDerivAt_ite_le' (hasDerivAt_const z _) (h2 z) ?_ ?_
  · rw [if_pos (by linarith)]; simp [eta2]; ring
  · intro hx; (try rw [hx]); rw [if_pos (by linarith)]; simp [eta3]; ring

lemma chi_eq_self {R z : ℝ} (hz : |z| ≤ R) : chi R z = z := by
  have ⟨h1, h2⟩ := abs_le.mp hz
  unfold chi
  rw [if_neg (by linarith)]
  by_cases h : z ≤ -R
  · rw [if_pos h]
    have hzeq : z = -R := le_antisymm h h1
    subst hzeq
    simp [eta]
  · rw [if_neg h, if_pos h2]

lemma eta_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |eta t| ≤ 8 ∧ |eta1 t| ≤ 32 ∧ |eta2 t| ≤ 120 ∧ |eta3 t| ≤ 360 := by
  have h2 : t ^ 2 ≤ 1 := by nlinarith
  have h3 : t ^ 3 ≤ 1 := by nlinarith
  have h4 : t ^ 4 ≤ 1 := by nlinarith
  have h5 : t ^ 5 ≤ 1 := by nlinarith
  have h6 : t ^ 6 ≤ 1 := by nlinarith
  have hp2 : 0 ≤ t ^ 2 := by positivity
  have hp3 : 0 ≤ t ^ 3 := by positivity
  have hp4 : 0 ≤ t ^ 4 := by positivity
  have hp5 : 0 ≤ t ^ 5 := by positivity
  have hp6 : 0 ≤ t ^ 6 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eta; rw [abs_le]; constructor <;> linarith
  · unfold eta1; rw [abs_le]; constructor <;> linarith
  · unfold eta2; rw [abs_le]; constructor <;> linarith
  · unfold eta3; rw [abs_le]; constructor <;> linarith

lemma chi_bounds {R : ℝ} (hR : 0 < R) (z : ℝ) :
    |chi R z| ≤ R + 8 ∧ |chi1 R z| ≤ 32 ∧ |chi2 R z| ≤ 120 ∧ |chi3 R z| ≤ 360 := by
  unfold chi chi1 chi2 chi3
  split_ifs with h1 h2 h3 h4
  · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    rw [abs_le]; constructor <;> linarith
  · have ht0 : 0 ≤ -R - z := by linarith
    have ht1 : -R - z ≤ 1 := by linarith
    have ⟨b0, b1, b2, b3⟩ := eta_bounds ht0 ht1
    have b0' := abs_le.mp b0
    refine ⟨?_, b1, by rwa [abs_neg], b3⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    rw [abs_le]; constructor <;> linarith
  · have ht0 : 0 ≤ z - R := by linarith
    have ht1 : z - R ≤ 1 := by linarith
    have ⟨b0, b1, b2, b3⟩ := eta_bounds ht0 ht1
    have b0' := abs_le.mp b0
    refine ⟨?_, b1, b2, b3⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    rw [abs_le]; constructor <;> linarith

noncomputable def psi (R z : ℝ) : ℝ := (chi R z) ^ 2
noncomputable def psi1 (R z : ℝ) : ℝ := 2 * chi R z * chi1 R z
noncomputable def psi2 (R z : ℝ) : ℝ := 2 * (chi1 R z) ^ 2 + 2 * chi R z * chi2 R z
noncomputable def psi3 (R z : ℝ) : ℝ := 6 * chi1 R z * chi2 R z + 2 * chi R z * chi3 R z

lemma psi_eq_sq {R z : ℝ} (hz : |z| ≤ R) : psi R z = z ^ 2 := by
  simp [psi, chi_eq_self hz]

lemma hasDerivAt_psi {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivAt (psi R) (psi1 R z) z := by
  unfold psi psi1
  have h := (hasDerivAt_chi hR z).pow 2
  refine hda_congr h (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)

lemma hasDerivAt_psi1 {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivAt (psi1 R) (psi2 R z) z := by
  unfold psi1 psi2
  have h := ((hasDerivAt_chi hR z).const_mul 2).mul (hasDerivAt_chi1 hR z)
  refine hda_congr h (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)

lemma hasDerivAt_psi2 {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivAt (psi2 R) (psi3 R z) z := by
  unfold psi2 psi3
  have h1 := ((hasDerivAt_chi1 hR z).pow 2).const_mul 2
  have h2 := ((hasDerivAt_chi hR z).const_mul 2).mul (hasDerivAt_chi2 hR z)
  refine hda_congr (h1.add h2) (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)

lemma psi_bounds {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z, |psi R z| ≤ C) ∧ (∀ z, |psi1 R z| ≤ C) ∧
      (∀ z, |psi2 R z| ≤ C) ∧ (∀ z, |psi3 R z| ≤ C) := by
  let B := R + 8
  have hB : 0 < B := by positivity
  refine ⟨1000 * B ^ 2 + 30000 * B + 30000, by positivity, ?_, ?_, ?_, ?_⟩
  · intro z
    have ⟨b0, _, _, _⟩ := chi_bounds hR z
    unfold psi
    have : (chi R z) ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp b0]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · intro z
    have ⟨b0, b1, _, _⟩ := chi_bounds hR z
    unfold psi1
    calc |2 * chi R z * chi1 R z| = 2 * |chi R z| * |chi1 R z| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * B * 32 := by nlinarith [abs_nonneg (chi R z), abs_nonneg (chi1 R z)]
      _ ≤ _ := by nlinarith
  · intro z
    have ⟨b0, b1, b2, _⟩ := chi_bounds hR z
    unfold psi2
    have hsq : (chi1 R z) ^ 2 ≤ 32 ^ 2 := by nlinarith [abs_le.mp b1]
    calc |2 * (chi1 R z) ^ 2 + 2 * chi R z * chi2 R z|
        ≤ |2 * (chi1 R z) ^ 2| + |2 * chi R z * chi2 R z| := abs_add_le _ _
      _ = 2 * (chi1 R z) ^ 2 + 2 * |chi R z| * |chi2 R z| := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * 32 ^ 2 + 2 * B * 120 := by nlinarith [abs_nonneg (chi R z), abs_nonneg (chi2 R z)]
      _ ≤ _ := by nlinarith
  · intro z
    have ⟨b0, b1, b2, b3⟩ := chi_bounds hR z
    unfold psi3
    calc |6 * chi1 R z * chi2 R z + 2 * chi R z * chi3 R z|
        ≤ |6 * chi1 R z * chi2 R z| + |2 * chi R z * chi3 R z| := abs_add_le _ _
      _ = 6 * |chi1 R z| * |chi2 R z| + 2 * |chi R z| * |chi3 R z| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 6 * 32 * 120 + 2 * B * 360 := by
          nlinarith [abs_nonneg (chi R z), abs_nonneg (chi1 R z), abs_nonneg (chi2 R z), abs_nonneg (chi3 R z)]
      _ ≤ _ := by nlinarith

-- Section 3: Gaussian heat kernel and heat semigroup

noncomputable def K (t y : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(y ^ 2) / (4 * t))

noncomputable def Kx (t y : ℝ) : ℝ :=
  -(y / (2 * t)) * K t y

noncomputable def Kxx (t y : ℝ) : ℝ :=
  (y ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * K t y

lemma K_pos {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < K t y := by
  unfold K
  have h1 : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  positivity

lemma hasDerivAt_K_y {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (K t) (Kx t y) y := by
  unfold Kx K
  have h1 : HasDerivAt (fun y => -(y ^ 2) / (4 * t)) (-(2 * y) / (4 * t)) y := by
    have := ((hasDerivAt_pow 2 y).neg).div_const (4 * t)
    refine hda_congr this (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have h2 := (h1.exp).const_mul (1 / Real.sqrt (4 * Real.pi * t))
  refine hda_congr h2 (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)

lemma hasDerivAt_Kx_y {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (Kx t) (Kxx t y) y := by
  unfold Kx Kxx
  have h1 : HasDerivAt (fun y => -(y / (2 * t))) (-(1 / (2 * t))) y := by
    have := ((hasDerivAt_id y).div_const (2 * t)).neg
    refine hda_congr this (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have h2 := h1.mul (hasDerivAt_K_y ht y)
  refine hda_congr h2 (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  · unfold Kx; first | ring | (field_simp; ring)

lemma hasDerivAt_K_t {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s => K s y) (Kxx t y) t := by
  unfold Kxx K
  have h4pt : 0 < 4 * Real.pi * t := by positivity
  have hsq : HasDerivAt (fun s => Real.sqrt (4 * Real.pi * s))
      ((4 * Real.pi) / (2 * Real.sqrt (4 * Real.pi * t))) t := by
    have hlin : HasDerivAt (fun s => 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
    have := hlin.sqrt h4pt.ne'
    refine hda_congr this (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have hinv : HasDerivAt (fun s => 1 / Real.sqrt (4 * Real.pi * s))
      (-((4 * Real.pi) / (2 * Real.sqrt (4 * Real.pi * t))) / (Real.sqrt (4 * Real.pi * t)) ^ 2) t := by
    refine hda_congr (hsq.inv (Real.sqrt_pos.mpr h4pt).ne') (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have hexp_arg : HasDerivAt (fun s => -(y ^ 2) / (4 * s)) (y ^ 2 / (4 * t ^ 2)) t := by
    have h4s : HasDerivAt (fun s => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have := (hasDerivAt_const t (-(y ^ 2))).div h4s (by positivity : (4 * t) ≠ 0)
    refine hda_congr this (fun s => ?_) ?_
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
    · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
  have hprod := hinv.mul hexp_arg.exp
  refine hda_congr hprod (fun s => ?_) ?_
  · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
  have hsq_sq : (Real.sqrt (4 * Real.pi * t)) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt h4pt.le
  have hsq_ne : Real.sqrt (4 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr h4pt).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hsq_sq]
  field_simp [ht.ne', hsq_ne, hpi_ne]
  ring

lemma integrable_K {t : ℝ} (ht : 0 < t) : Integrable (K t) := by
  have hb : 0 < (1 / (4 * t)) := by positivity
  have h := (integrable_exp_neg_mul_sq hb).const_mul (1 / Real.sqrt (4 * Real.pi * t))
  refine h.congr (ae_of_all _ fun y => ?_)
  unfold K
  congr 2; ring

lemma integral_K {t : ℝ} (ht : 0 < t) : ∫ y, K t y = 1 := by
  have hb : 0 < (1 / (4 * t)) := by positivity
  have heq : (fun y => K t y) = fun y => (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(1 / (4 * t)) * y ^ 2) := by
    ext y; unfold K; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian]
  have h1 : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by first | (field_simp; ring) | field_simp
  rw [h1]
  have hpos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

lemma integrable_abs_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => |y| * Real.exp (-b * y ^ 2)) := by
  have h := (integrable_mul_exp_neg_mul_sq hb).norm
  refine h.congr (ae_of_all _ fun y => ?_)
  simp [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma integrable_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => y ^ 2 * Real.exp (-b * y ^ 2)) := by
  have hdom : Integrable (fun y : ℝ => (2 / b) * Real.exp (-(b / 2) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hb)).const_mul (2 / b)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : 1 + (b / 2) * y ^ 2 ≤ Real.exp ((b / 2) * y ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * y ^ 2)]
  have h1 : y ^ 2 ≤ (2 / b) * Real.exp ((b / 2) * y ^ 2) := by
    have : (b / 2) * y ^ 2 ≤ Real.exp ((b / 2) * y ^ 2) := by linarith
    calc y ^ 2 = (2 / b) * ((b / 2) * y ^ 2) := by field_simp [hb.ne']
      _ ≤ (2 / b) * Real.exp ((b / 2) * y ^ 2) := by gcongr
  calc y ^ 2 * Real.exp (-b * y ^ 2)
      ≤ ((2 / b) * Real.exp ((b / 2) * y ^ 2)) * Real.exp (-b * y ^ 2) := by gcongr
    _ = (2 / b) * Real.exp (-(b / 2) * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrable_Kx {t : ℝ} (ht : 0 < t) : Integrable (Kx t) := by
  have hb : 0 < (1 / (4 * t)) := by positivity
  have hdom : Integrable (fun y : ℝ => (1 / (2 * t * Real.sqrt (4 * Real.pi * t))) * (|y| * Real.exp (-(1 / (4 * t)) * y ^ 2))) :=
    (integrable_abs_mul_exp hb).const_mul _
  refine hdom.mono' (by unfold Kx K; fun_prop) (ae_of_all _ fun y => ?_)
  unfold Kx K
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t),
      abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (4 * Real.pi * t)),
      abs_of_pos (Real.exp_pos _)]
  have heq : -(y ^ 2) / (4 * t) = -(1 / (4 * t)) * y ^ 2 := by ring
  rw [heq]
  have hsq : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  apply le_of_eq
  field_simp [ht.ne', hsq.ne']

lemma integrable_Kxx {t : ℝ} (ht : 0 < t) : Integrable (Kxx t) := by
  have hb : 0 < (1 / (4 * t)) := by positivity
  have h1 : Integrable (fun y : ℝ => (1 / (4 * t ^ 2 * Real.sqrt (4 * Real.pi * t))) * (y ^ 2 * Real.exp (-(1 / (4 * t)) * y ^ 2))) :=
    (integrable_sq_mul_exp hb).const_mul _
  have h2 : Integrable (fun y : ℝ => (1 / (2 * t * Real.sqrt (4 * Real.pi * t))) * Real.exp (-(1 / (4 * t)) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  refine (h1.add h2).mono' (by unfold Kxx K; fun_prop) (ae_of_all _ fun y => ?_)
  simp only [Pi.add_apply]
  unfold Kxx K
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / Real.sqrt (4 * Real.pi * t)),
      abs_of_pos (Real.exp_pos _)]
  have htri : |y ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| ≤ y ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
    calc |y ^ 2 / (4 * t ^ 2) - 1 / (2 * t)|
        ≤ |y ^ 2 / (4 * t ^ 2)| + |1 / (2 * t)| := abs_sub _ _
      _ = y ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
          rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
  have heq : -(y ^ 2) / (4 * t) = -(1 / (4 * t)) * y ^ 2 := by ring
  rw [heq]
  have hsq : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  calc |y ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| * (1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(1 / (4 * t)) * y ^ 2))
      ≤ (y ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(1 / (4 * t)) * y ^ 2)) := by
        gcongr
    _ = _ := by first | (field_simp [ht.ne', hsq.ne']; ring) | field_simp [ht.ne', hsq.ne'] | ring

lemma integral_abs_Kx {t : ℝ} (ht : 0 < t) :
    ∫ y, |Kx t y| = 1 / Real.sqrt (Real.pi * t) := by
  have hint : Integrable (fun y => |Kx t y|) := (integrable_Kx ht).abs
  have hsplit : ∫ y, |Kx t y| = (∫ y in Iic (0 : ℝ), |Kx t y|) + (∫ y in Ioi (0 : ℝ), |Kx t y|) := by
    have h := setIntegral_union (μ := volume) (f := fun y => |Kx t y|) (Iic_disjoint_Ioi (le_refl (0 : ℝ))) measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [Iic_union_Ioi, setIntegral_univ] at h
    exact h
  have heven : ∀ y, |Kx t (-y)| = |Kx t y| := fun y => by
    unfold Kx K; simp [abs_mul, abs_div]
  have hIic : ∫ y in Iic (0 : ℝ), |Kx t y| = ∫ y in Ioi (0 : ℝ), |Kx t y| := by
    have h1 := integral_comp_neg_Iic (0 : ℝ) (fun y => |Kx t y|)
    simp only [heven, neg_zero] at h1
    exact h1
  have hIoi : ∫ y in Ioi (0 : ℝ), |Kx t y| = 1 / Real.sqrt (4 * Real.pi * t) := by
    let F : ℝ → ℝ := fun y => -(1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(y ^ 2) / (4 * t))
    have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt F (|Kx t y|) y := fun y hy => by
      have hy0 : 0 ≤ y := mem_Ici.mp hy
      have h1 : HasDerivAt (fun y => -(y ^ 2) / (4 * t)) (-(2 * y) / (4 * t)) y := by
        have := ((hasDerivAt_pow 2 y).neg).div_const (4 * t)
        refine hda_congr this (fun s => ?_) ?_
        · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
        · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | (norm_num; ring) | norm_num | (field_simp; ring) | field_simp)
      have h2 := (h1.exp).const_mul (-(1 / Real.sqrt (4 * Real.pi * t)))
      refine hda_congr h2 (fun s => rfl) ?_
      unfold Kx K
      rw [abs_mul, abs_neg, abs_div, abs_of_nonneg hy0, abs_of_pos (by positivity : (0 : ℝ) < 2 * t),
          abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (4 * Real.pi * t)),
          abs_of_pos (Real.exp_pos _)]
      first | ring | (field_simp; ring) | field_simp
    have ht0 : Tendsto F (𝓝[>] 0) (𝓝 (-(1 / Real.sqrt (4 * Real.pi * t)))) := by
      have hc : Continuous F := by unfold F; fun_prop
      have h0 : F 0 = -(1 / Real.sqrt (4 * Real.pi * t)) := by simp [F]
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htinf : Tendsto F atTop (𝓝 0) := by
      have harg : Tendsto (fun y : ℝ => -(y ^ 2) / (4 * t)) atTop atBot := by
        have hsq : Tendsto (fun y : ℝ => y ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hdiv : Tendsto (fun y : ℝ => y ^ 2 / (4 * t)) atTop atTop :=
          hsq.atTop_div_const (by positivity)
        have hneg := tendsto_neg_atTop_atBot.comp hdiv
        refine hneg.congr fun y => by simp [neg_div]
      have hexp := Real.tendsto_exp_atBot.comp harg
      simpa [F] using hexp.const_mul (-(1 / Real.sqrt (4 * Real.pi * t)))
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn htinf
    rw [hres]
    simp [F]
  rw [hsplit, hIic, hIoi]
  have hsq : Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt (Real.pi * t) := by
    rw [show 4 * Real.pi * t = 4 * (Real.pi * t) by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have hpos : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']
  ring

lemma integral_sq_mul_K_le {t : ℝ} (ht : 0 < t) :
    ∫ y, y ^ 2 * K t y ≤ 8 * Real.sqrt 2 * t := by
  have hb : 0 < (1 / (8 * t)) := by positivity
  have hdom : Integrable (fun y : ℝ => (8 * t / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(1 / (8 * t)) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hint : Integrable (fun y : ℝ => y ^ 2 * K t y) := by
    have h := (integrable_sq_mul_exp (by positivity : 0 < 1 / (4 * t))).const_mul (1 / Real.sqrt (4 * Real.pi * t))
    refine h.congr (ae_of_all _ fun y => ?_)
    unfold K; ring_nf
  have hle : ∀ y : ℝ, y ^ 2 * K t y ≤ (8 * t / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(1 / (8 * t)) * y ^ 2) := fun y => by
    unfold K
    have hexp : 1 + y ^ 2 / (8 * t) ≤ Real.exp (y ^ 2 / (8 * t)) := by
      linarith [Real.add_one_le_exp (y ^ 2 / (8 * t))]
    have hy2 : y ^ 2 ≤ 8 * t * Real.exp (y ^ 2 / (8 * t)) := by
      have : y ^ 2 / (8 * t) ≤ Real.exp (y ^ 2 / (8 * t)) := by linarith
      calc y ^ 2 = 8 * t * (y ^ 2 / (8 * t)) := by field_simp [ht.ne']
        _ ≤ 8 * t * Real.exp (y ^ 2 / (8 * t)) := by gcongr
    have hsq : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
    calc y ^ 2 * (1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(y ^ 2) / (4 * t)))
        ≤ (8 * t * Real.exp (y ^ 2 / (8 * t))) * (1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(y ^ 2) / (4 * t))) := by
          gcongr
      _ = (8 * t / Real.sqrt (4 * Real.pi * t)) * (Real.exp (y ^ 2 / (8 * t)) * Real.exp (-(y ^ 2) / (4 * t))) := by
          ring
      _ = (8 * t / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(1 / (8 * t)) * y ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  calc ∫ y, y ^ 2 * K t y
      ≤ ∫ y, (8 * t / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(1 / (8 * t)) * y ^ 2) :=
        integral_mono hint hdom hle
    _ = (8 * t / Real.sqrt (4 * Real.pi * t)) * Real.sqrt (Real.pi / (1 / (8 * t))) := by
        rw [integral_const_mul, integral_gaussian]
    _ = 8 * Real.sqrt 2 * t := by
        have h1 : Real.pi / (1 / (8 * t)) = 2 * (4 * Real.pi * t) := by first | (field_simp [ht.ne']; ring) | field_simp [ht.ne'] | ring
        rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (4 * Real.pi * t)]
        have hsq : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hsq.ne']

noncomputable def heat (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if 0 < t then ∫ y, K t y * f (x - y) else f x

noncomputable def heatX (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if 0 < t then ∫ y, Kx t y * f (x - y) else 0

lemma integrable_K_mul {f : ℝ → ℝ} {t M : ℝ} (ht : 0 < t)
    (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M) (x : ℝ) :
    Integrable (fun y => K t y * f (x - y)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  refine ((integrable_K ht).const_mul M).mono' (by unfold K; fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_pos ht y)]
  calc K t y * |f (x - y)| ≤ K t y * M := mul_le_mul_of_nonneg_left (hb _) (K_pos ht y).le
    _ = M * K t y := mul_comm _ _

lemma integrable_Kx_mul {f : ℝ → ℝ} {t M : ℝ} (ht : 0 < t)
    (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M) (x : ℝ) :
    Integrable (fun y => Kx t y * f (x - y)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  refine ((integrable_Kx ht).abs.const_mul M).mono' (by unfold Kx K; fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |Kx t y| * |f (x - y)| ≤ |Kx t y| * M := by gcongr; exact hb _
    _ = M * |Kx t y| := mul_comm _ _

lemma heat_bound {f : ℝ → ℝ} {t M : ℝ} (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M) (x : ℝ) :
    |heat f x t| ≤ M := by
  unfold heat
  split_ifs with ht
  · have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
    calc |∫ y, K t y * f (x - y)|
        ≤ ∫ y, |K t y * f (x - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, M * K t y := by
          refine integral_mono (integrable_K_mul ht hcont hb x).abs ((integrable_K ht).const_mul M) (fun y => ?_)
          rw [abs_mul, abs_of_pos (K_pos ht y), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hb _) (K_pos ht y).le
      _ = M := by rw [integral_const_mul, integral_K ht, mul_one]
  · exact hb x

lemma heatX_bound {f : ℝ → ℝ} {t M : ℝ} (ht : 0 < t)
    (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M) (x : ℝ) :
    |heatX f x t| ≤ M / Real.sqrt (Real.pi * t) := by
  unfold heatX
  rw [if_pos ht]
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  calc |∫ y, Kx t y * f (x - y)|
      ≤ ∫ y, |Kx t y * f (x - y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |Kx t y| := by
        refine integral_mono (integrable_Kx_mul ht hcont hb x).abs ((integrable_Kx ht).abs.const_mul M) (fun y => ?_)
        rw [abs_mul, mul_comm M]
        gcongr; exact hb _
    _ = M * (1 / Real.sqrt (Real.pi * t)) := by
        rw [integral_const_mul, integral_abs_Kx ht]
    _ = M / Real.sqrt (Real.pi * t) := by ring

lemma heat_periodic {f : ℝ → ℝ} {P : ℝ} (hper : Function.Periodic f P) (t : ℝ) :
    Function.Periodic (fun x => heat f x t) P := by
  intro x
  unfold heat
  split_ifs
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    have : x + P - y = (x - y) + P := by ring
    rw [this, hper (x - y)]
  · exact hper x

lemma heatX_periodic {f : ℝ → ℝ} {P : ℝ} (hper : Function.Periodic f P) (t : ℝ) :
    Function.Periodic (fun x => heatX f x t) P := by
  intro x
  unfold heatX
  split_ifs
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    have : x + P - y = (x - y) + P := by ring
    rw [this, hper (x - y)]
  · rfl

lemma heat_sub_self_le {f : ℝ → ℝ} {x t M δ ε : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M)
    (hloc : ∀ y, |y| < δ → |f (x - y) - f x| ≤ ε) :
    |heat f x t - f x| ≤ ε + 16 * Real.sqrt 2 * M * t / δ ^ 2 := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  unfold heat
  rw [if_pos ht]
  have hsub : (∫ y, K t y * f (x - y)) - f x = ∫ y, K t y * (f (x - y) - f x) := by
    have h1 : f x = ∫ y, K t y * f x := by rw [integral_mul_const, integral_K ht, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub (integrable_K_mul ht hcont hb x) ((integrable_K ht).mul_const (f x))]
    congr 1; ext y; ring
  rw [hsub]
  have hint_sq : Integrable (fun y => y ^ 2 * K t y) := by
    have h := (integrable_sq_mul_exp (by positivity : 0 < 1 / (4 * t))).const_mul (1 / Real.sqrt (4 * Real.pi * t))
    refine h.congr (ae_of_all _ fun y => ?_); unfold K; ring_nf
  have hdom : Integrable (fun y => ε * K t y + (2 * M / δ ^ 2) * (y ^ 2 * K t y)) :=
    ((integrable_K ht).const_mul ε).add (hint_sq.const_mul _)
  have hint_lhs : Integrable (fun y => |K t y * (f (x - y) - f x)|) := by
    have h1 := (integrable_K_mul ht hcont hb x).sub ((integrable_K ht).mul_const (f x))
    refine h1.abs.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]
    congr 1; ring
  calc |∫ y, K t y * (f (x - y) - f x)|
      ≤ ∫ y, |K t y * (f (x - y) - f x)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (ε * K t y + (2 * M / δ ^ 2) * (y ^ 2 * K t y)) := by
        refine integral_mono hint_lhs hdom (fun y => ?_)
        rw [abs_mul, abs_of_pos (K_pos ht y)]
        have hpt : |f (x - y) - f x| ≤ ε + (2 * M / δ ^ 2) * y ^ 2 := by
          by_cases hy : |y| < δ
          · have h1 := hloc y hy
            have h2 : 0 ≤ (2 * M / δ ^ 2) * y ^ 2 := by positivity
            linarith
          · push_neg at hy
            have h1 : |f (x - y) - f x| ≤ 2 * M := by
              calc |f (x - y) - f x| ≤ |f (x - y)| + |f x| := abs_sub _ _
                _ ≤ M + M := add_le_add (hb _) (hb _)
                _ = 2 * M := by ring
            have h2 : δ ^ 2 ≤ y ^ 2 := by
              have : |y| ^ 2 ≥ δ ^ 2 := by nlinarith
              simpa [sq_abs] using this
            have h3 : 2 * M ≤ (2 * M / δ ^ 2) * y ^ 2 := by
              have : 1 ≤ y ^ 2 / δ ^ 2 := (one_le_div (by positivity)).mpr h2
              calc 2 * M = 2 * M * 1 := by ring
                _ ≤ 2 * M * (y ^ 2 / δ ^ 2) := by gcongr
                _ = (2 * M / δ ^ 2) * y ^ 2 := by ring
            linarith
        have hkpos := K_pos ht y
        calc K t y * |f (x - y) - f x|
            ≤ K t y * (ε + (2 * M / δ ^ 2) * y ^ 2) := by gcongr
          _ = ε * K t y + (2 * M / δ ^ 2) * (y ^ 2 * K t y) := by ring
    _ = ε * (∫ y, K t y) + (2 * M / δ ^ 2) * (∫ y, y ^ 2 * K t y) := by
        rw [integral_add ((integrable_K ht).const_mul ε) (hint_sq.const_mul _),
            integral_const_mul, integral_const_mul]
    _ ≤ ε * 1 + (2 * M / δ ^ 2) * (8 * Real.sqrt 2 * t) := by
        rw [integral_K ht]
        gcongr
        exact integral_sq_mul_K_le ht
    _ = ε + 16 * Real.sqrt 2 * M * t / δ ^ 2 := by ring

lemma continuousOn_heat_pos {f : ℝ → ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => heat (fun y => f y p.2.1) p.1 p.2.2)
      (univ ×ˢ (Icc 0 T ×ˢ Ioi 0)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0 0 (left_mem_Icc.mpr hT))
  intro ⟨x₀, s₀, t₀⟩ ⟨_, hs₀, ht₀⟩
  have ht₀pos : 0 < t₀ := mem_Ioi.mp ht₀
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Icc 0 T ×ˢ Icc (t₀ / 2) (2 * t₀))
  have hS_nhds : S ∈ 𝓝[univ ×ˢ (Icc 0 T ×ˢ Ioi 0)] (x₀, s₀, t₀) := by
    have hmem : univ ×ˢ (univ ×ˢ Ioo (t₀ / 2) (2 * t₀)) ∈ 𝓝 (x₀, s₀, t₀) :=
      (isOpen_univ.prod (isOpen_univ.prod isOpen_Ioo)).mem_nhds
        ⟨trivial, trivial, by linarith, by linarith⟩
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hmem) ?_
    rintro ⟨x, s, t⟩ ⟨⟨_, hs, _⟩, ⟨_, _, ht1, ht2⟩⟩
    exact ⟨trivial, hs, ht1.le, ht2.le⟩
  have hcontS : ContinuousOn (fun p : ℝ × ℝ × ℝ => ∫ y, K p.2.2 y * f (p.1 - y) p.2.1) S := by
    let bound : ℝ → ℝ := fun y =>
      (M / Real.sqrt (4 * Real.pi * (t₀ / 2))) * Real.exp (-(1 / (4 * (2 * t₀))) * y ^ 2)
    have hbound_int : Integrable bound :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * (2 * t₀)))).const_mul _
    refine continuousOn_of_dominated ?_ ?_ hbound_int ?_
    · rintro ⟨x, s, t⟩ ⟨_, hs, ht1, _⟩
      have htpos : 0 < t := by linarith
      have hfc : Continuous (fun y => f y s) :=
        hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hs⟩)
      exact (integrable_K_mul htpos hfc (fun y => hb y s hs) x).aestronglyMeasurable
    · rintro ⟨x, s, t⟩ ⟨_, hs, ht1, ht2⟩
      refine ae_of_all _ fun y => ?_
      have htpos : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_pos htpos y)]
      unfold K
      have hsq1 : Real.sqrt (4 * Real.pi * (t₀ / 2)) ≤ Real.sqrt (4 * Real.pi * t) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      have hsq_pos : 0 < Real.sqrt (4 * Real.pi * (t₀ / 2)) := Real.sqrt_pos.mpr (by positivity)
      have hexp : Real.exp (-(y ^ 2) / (4 * t)) ≤ Real.exp (-(1 / (4 * (2 * t₀))) * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        have h1 : (1 / (4 * (2 * t₀))) ≤ 1 / (4 * t) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : (1 / (4 * (2 * t₀))) * y ^ 2 ≤ (1 / (4 * t)) * y ^ 2 := by gcongr
        have h3 : -(y ^ 2) / (4 * t) = -(1 / (4 * t)) * y ^ 2 := by ring
        linarith
      calc 1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(y ^ 2) / (4 * t)) * |f (x - y) s|
          ≤ 1 / Real.sqrt (4 * Real.pi * (t₀ / 2)) * Real.exp (-(1 / (4 * (2 * t₀))) * y ^ 2) * M := by
            have hinv : 1 / Real.sqrt (4 * Real.pi * t) ≤ 1 / Real.sqrt (4 * Real.pi * (t₀ / 2)) :=
              one_div_le_one_div_of_le hsq_pos hsq1
            gcongr
            exact hb (x - y) s hs
        _ = bound y := by simp only [bound]; ring
    · refine ae_of_all _ fun y => ?_
      have hK : ContinuousOn (fun p : ℝ × ℝ × ℝ => K p.2.2 y) S := by
        unfold K
        have hpos : ∀ p ∈ S, 0 < p.2.2 := fun p hp => by
          have h := hp.2.2.1
          linarith
        refine ContinuousOn.mul ?_ ?_
        · exact continuousOn_const.div (Continuous.continuousOn (by fun_prop)) (fun p hp => (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hpos p hp))).ne')
        · refine Real.continuous_exp.comp_continuousOn ?_
          exact continuousOn_const.div (Continuous.continuousOn (by fun_prop)) (fun p hp => (mul_pos (by norm_num) (hpos p hp)).ne')
      have hg : Continuous (fun p : ℝ × ℝ × ℝ => ((p.1 - y, p.2.1) : ℝ × ℝ)) := by fun_prop
      have hmaps : MapsTo (fun p : ℝ × ℝ × ℝ => ((p.1 - y, p.2.1) : ℝ × ℝ)) S (univ ×ˢ Icc 0 T) :=
        fun p hp => ⟨trivial, hp.2.1⟩
      have hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f (p.1 - y) p.2.1) S :=
        hcont.comp hg.continuousOn hmaps
      exact hK.mul hf
  have hcw := hcontS (x₀, s₀, t₀) ⟨trivial, hs₀, by linarith, by linarith⟩
  have hcw' : ContinuousWithinAt (fun p : ℝ × ℝ × ℝ => ∫ y, K p.2.2 y * f (p.1 - y) p.2.1)
      (univ ×ˢ (Icc 0 T ×ˢ Ioi 0)) (x₀, s₀, t₀) :=
    hcw.mono_of_mem_nhdsWithin hS_nhds
  refine hcw'.congr_of_eventuallyEq ?_ (by simp [heat, ht₀pos])
  filter_upwards [self_mem_nhdsWithin] with ⟨x, s, t⟩ ⟨_, _, ht⟩
  simp [heat, mem_Ioi.mp ht]

lemma continuousOn_heatX_pos {f : ℝ → ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => heatX (fun y => f y p.2.1) p.1 p.2.2)
      (univ ×ˢ (Icc 0 T ×ˢ Ioi 0)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0 0 (left_mem_Icc.mpr hT))
  intro ⟨x₀, s₀, t₀⟩ ⟨_, hs₀, ht₀⟩
  have ht₀pos : 0 < t₀ := mem_Ioi.mp ht₀
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Icc 0 T ×ˢ Icc (t₀ / 2) (2 * t₀))
  have hS_nhds : S ∈ 𝓝[univ ×ˢ (Icc 0 T ×ˢ Ioi 0)] (x₀, s₀, t₀) := by
    have hmem : univ ×ˢ (univ ×ˢ Ioo (t₀ / 2) (2 * t₀)) ∈ 𝓝 (x₀, s₀, t₀) :=
      (isOpen_univ.prod (isOpen_univ.prod isOpen_Ioo)).mem_nhds
        ⟨trivial, trivial, by linarith, by linarith⟩
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hmem) ?_
    rintro ⟨x, s, t⟩ ⟨⟨_, hs, _⟩, ⟨_, _, ht1, ht2⟩⟩
    exact ⟨trivial, hs, ht1.le, ht2.le⟩
  have hcontS : ContinuousOn (fun p : ℝ × ℝ × ℝ => ∫ y, Kx p.2.2 y * f (p.1 - y) p.2.1) S := by
    let bound : ℝ → ℝ := fun y =>
      (M / (2 * (t₀ / 2) * Real.sqrt (4 * Real.pi * (t₀ / 2)))) *
        (|y| * Real.exp (-(1 / (4 * (2 * t₀))) * y ^ 2))
    have hbound_int : Integrable bound :=
      (integrable_abs_mul_exp (by positivity : 0 < 1 / (4 * (2 * t₀)))).const_mul _
    refine continuousOn_of_dominated ?_ ?_ hbound_int ?_
    · rintro ⟨x, s, t⟩ ⟨_, hs, ht1, _⟩
      have htpos : 0 < t := by linarith
      have hfc : Continuous (fun y => f y s) :=
        hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hs⟩)
      exact (integrable_Kx_mul htpos hfc (fun y => hb y s hs) x).aestronglyMeasurable
    · rintro ⟨x, s, t⟩ ⟨_, hs, ht1, ht2⟩
      refine ae_of_all _ fun y => ?_
      have htpos : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_mul]
      unfold Kx K
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t),
          abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (4 * Real.pi * t)),
          abs_of_pos (Real.exp_pos _)]
      have hsq1 : Real.sqrt (4 * Real.pi * (t₀ / 2)) ≤ Real.sqrt (4 * Real.pi * t) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      have hsq_pos : 0 < Real.sqrt (4 * Real.pi * (t₀ / 2)) := Real.sqrt_pos.mpr (by positivity)
      have hexp : Real.exp (-(y ^ 2) / (4 * t)) ≤ Real.exp (-(1 / (4 * (2 * t₀))) * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        have h1 : (1 / (4 * (2 * t₀))) ≤ 1 / (4 * t) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : (1 / (4 * (2 * t₀))) * y ^ 2 ≤ (1 / (4 * t)) * y ^ 2 := by gcongr
        have h3 : -(y ^ 2) / (4 * t) = -(1 / (4 * t)) * y ^ 2 := by ring
        linarith
      have hdiv : |y| / (2 * t) ≤ |y| / (2 * (t₀ / 2)) := by gcongr
      have hinv : 1 / Real.sqrt (4 * Real.pi * t) ≤ 1 / Real.sqrt (4 * Real.pi * (t₀ / 2)) :=
        one_div_le_one_div_of_le hsq_pos hsq1
      calc |y| / (2 * t) * (1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(y ^ 2) / (4 * t))) * |f (x - y) s|
          ≤ |y| / (2 * (t₀ / 2)) * (1 / Real.sqrt (4 * Real.pi * (t₀ / 2)) *
              Real.exp (-(1 / (4 * (2 * t₀))) * y ^ 2)) * M := by
            gcongr; exact hb (x - y) s hs
        _ = bound y := by simp only [bound]; field_simp [ht₀pos.ne', hsq_pos.ne']
    · refine ae_of_all _ fun y => ?_
      have hKx : ContinuousOn (fun p : ℝ × ℝ × ℝ => Kx p.2.2 y) S := by
        unfold Kx K
        have hpos : ∀ p ∈ S, 0 < p.2.2 := fun p hp => by
          have h := hp.2.2.1
          linarith
        refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
        · refine ContinuousOn.neg ?_
          exact continuousOn_const.div (Continuous.continuousOn (by fun_prop)) (fun p hp => (mul_pos (by norm_num) (hpos p hp)).ne')
        · exact continuousOn_const.div (Continuous.continuousOn (by fun_prop)) (fun p hp => (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hpos p hp))).ne')
        · refine Real.continuous_exp.comp_continuousOn ?_
          exact continuousOn_const.div (Continuous.continuousOn (by fun_prop)) (fun p hp => (mul_pos (by norm_num) (hpos p hp)).ne')
      have hg : Continuous (fun p : ℝ × ℝ × ℝ => ((p.1 - y, p.2.1) : ℝ × ℝ)) := by fun_prop
      have hmaps : MapsTo (fun p : ℝ × ℝ × ℝ => ((p.1 - y, p.2.1) : ℝ × ℝ)) S (univ ×ˢ Icc 0 T) :=
        fun p hp => ⟨trivial, hp.2.1⟩
      have hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f (p.1 - y) p.2.1) S :=
        hcont.comp hg.continuousOn hmaps
      exact hKx.mul hf
  have hcw := hcontS (x₀, s₀, t₀) ⟨trivial, hs₀, by linarith, by linarith⟩
  have hcw' : ContinuousWithinAt (fun p : ℝ × ℝ × ℝ => ∫ y, Kx p.2.2 y * f (p.1 - y) p.2.1)
      (univ ×ˢ (Icc 0 T ×ˢ Ioi 0)) (x₀, s₀, t₀) :=
    hcw.mono_of_mem_nhdsWithin hS_nhds
  refine hcw'.congr_of_eventuallyEq ?_ (by simp [heatX, ht₀pos])
  filter_upwards [self_mem_nhdsWithin] with ⟨x, s, t⟩ ⟨_, _, ht⟩
  simp [heatX, mem_Ioi.mp ht]

lemma continuousOn_heat_param {f : ℝ → ℝ → ℝ} {P T M : ℝ} (hP : 0 < P) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hper : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f x s) P)
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => heat (fun y => f y p.2.1) p.1 p.2.2)
      (univ ×ˢ (Icc 0 T ×ˢ Ici 0)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0 0 (left_mem_Icc.mpr hT))
  have hpos := continuousOn_heat_pos hT hcont hb
  have huc := periodic_param_uniformContinuous hP hT hcont hper
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ⟨x₀, s₀, t₀⟩ ⟨_, hs₀, ht₀⟩
  rcases eq_or_lt_of_le (mem_Ici.mp ht₀) with rfl | ht₀pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := huc (ε / 3) (by positivity)
    let η := min δ (ε * δ ^ 2 / (3 * (16 * Real.sqrt 2 * M + 1)))
    have hη : 0 < η := lt_min hδ (by positivity)
    refine ⟨η, hη, fun ⟨x, s, t⟩ ⟨_, hs, ht⟩ hdist => ?_⟩
    have hdx : |x - x₀| < η := by
      have := lt_of_le_of_lt (le_max_left _ _) hdist
      simpa [Real.dist_eq] using this
    have hds : |s - s₀| < η := by
      have := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hdist
      simpa [Real.dist_eq] using this
    have hdt : |t - 0| < η := by
      have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hdist
      simpa [Real.dist_eq] using this
    have h_fdiff : |f x s - f x₀ s₀| < ε / 3 := by
      have hd : dist (x, s) (x₀, s₀) < δ := by
        have hηδ : η ≤ δ := min_le_left _ _
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · show dist x x₀ < δ
          rw [Real.dist_eq]; exact lt_of_lt_of_le hdx hηδ
        · show dist s s₀ < δ
          rw [Real.dist_eq]; exact lt_of_lt_of_le hds hηδ
      have h := hδf (x, s) ⟨trivial, hs⟩ (x₀, s₀) ⟨trivial, hs₀⟩ hd
      rw [Real.dist_eq] at h
      exact h
    simp only [Real.dist_eq, heat, lt_irrefl, ↓reduceIte]
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htpos
    · simp only [lt_irrefl, ↓reduceIte]; linarith
    · have hfc : Continuous (fun y => f y s) :=
        hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hs⟩)
      have hloc : ∀ y, |y| < δ → |f (x - y) s - f x s| ≤ ε / 3 := fun y hy => by
        have hd : dist (x - y, s) (x, s) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [Real.dist_eq] using hy, by simp [hδ]⟩
        have h := hδf (x - y, s) ⟨trivial, hs⟩ (x, s) ⟨trivial, hs⟩ hd
        rw [Real.dist_eq] at h
        exact h.le
      have h1 := heat_sub_self_le htpos hδ (by positivity : 0 ≤ ε / 3) hfc (fun y => hb y s hs) hloc
      have ht_lt : t < ε * δ ^ 2 / (3 * (16 * Real.sqrt 2 * M + 1)) := by
        have : t < η := by simpa [abs_of_pos htpos] using hdt
        exact lt_of_lt_of_le this (min_le_right _ _)
      have h2 : 16 * Real.sqrt 2 * M * t / δ ^ 2 < ε / 3 := by
        have hden : 0 < 16 * Real.sqrt 2 * M + 1 := by positivity
        have h3 : 16 * Real.sqrt 2 * M * t ≤ (16 * Real.sqrt 2 * M + 1) * t := by nlinarith
        have h4 : (16 * Real.sqrt 2 * M + 1) * t < ε * δ ^ 2 / 3 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (16 * Real.sqrt 2 * M + 1))).mp ht_lt
          linarith
        have h5 : 16 * Real.sqrt 2 * M * t < ε * δ ^ 2 / 3 := lt_of_le_of_lt h3 h4
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)]
        linarith
      have htri : |heat (fun y => f y s) x t - f x₀ s₀| ≤
          |heat (fun y => f y s) x t - f x s| + |f x s - f x₀ s₀| := abs_sub_le _ _ _
      simp only [heat, htpos, ↓reduceIte] at h1 htri ⊢
      linarith
  · have hnhds : univ ×ˢ (Icc 0 T ×ˢ Ioi 0) ∈ 𝓝[univ ×ˢ (Icc 0 T ×ˢ Ici 0)] (x₀, s₀, t₀) := by
      have hmem : univ ×ˢ (univ ×ˢ Ioi (0 : ℝ)) ∈ 𝓝 (x₀, s₀, t₀) :=
        (isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)).mem_nhds ⟨trivial, trivial, ht₀pos⟩
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hmem) ?_
      rintro ⟨x, s, t⟩ ⟨⟨_, hs, _⟩, ⟨_, _, ht⟩⟩
      exact ⟨trivial, hs, ht⟩
    exact (hpos (x₀, s₀, t₀) ⟨trivial, hs₀, ht₀pos⟩).mono_of_mem_nhdsWithin hnhds

lemma continuousOn_heat_const {f : ℝ → ℝ} {P M : ℝ} (hP : 0 < P)
    (hcont : Continuous f) (hper : Function.Periodic f P) (hb : ∀ y, |f y| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ => heat f p.1 p.2) (univ ×ˢ Ici 0) := by
  have hp := continuousOn_heat_param (f := fun x _ => f x) hP le_rfl
    (hcont.comp continuous_fst).continuousOn (fun _ _ => hper) (fun x _ _ => hb x)
  have hg : Continuous (fun p : ℝ × ℝ => ((p.1, (0 : ℝ), p.2) : ℝ × ℝ × ℝ)) := by fun_prop
  exact hp.comp hg.continuousOn (fun p hp' => ⟨trivial, ⟨le_rfl, le_rfl⟩, hp'.2⟩)

lemma hasDerivAt_heat_x {f : ℝ → ℝ} {t M : ℝ} (ht : 0 < t)
    (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M) (x : ℝ) :
    HasDerivAt (fun z => heat f z t) (heatX f x t) x := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  have hrew : (fun z => heat f z t) = fun z => ∫ w, K t (z - w) * f w := by
    ext z; unfold heat; rw [if_pos ht]
    simpa using (MeasureTheory.integral_sub_left_eq_self (fun y => K t y * f (z - y)) volume z).symm
  have hrewX : heatX f x t = ∫ w, Kx t (x - w) * f w := by
    unfold heatX; rw [if_pos ht]
    simpa using (MeasureTheory.integral_sub_left_eq_self (fun y => Kx t y * f (x - y)) volume x).symm
  rw [hrew, hrewX]
  let bound : ℝ → ℝ := fun w =>
    M * ((|x - w| + 1) / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t)) *
      Real.exp (1 / (4 * t)) * Real.exp (-(1 / (8 * t)) * (x - w) ^ 2)
  have hbound_int : Integrable bound := by
    have h1 : Integrable (fun u : ℝ => |u| * Real.exp (-(1 / (8 * t)) * u ^ 2)) :=
      integrable_abs_mul_exp (by positivity)
    have h2 : Integrable (fun u : ℝ => Real.exp (-(1 / (8 * t)) * u ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    have h3 : Integrable (fun u : ℝ => (|u| + 1) * Real.exp (-(1 / (8 * t)) * u ^ 2)) :=
      (h1.add h2).congr (ae_of_all _ fun u => by simp only [Pi.add_apply]; ring)
    have h4 : Integrable (fun w : ℝ => (|x - w| + 1) * Real.exp (-(1 / (8 * t)) * (x - w) ^ 2)) :=
      h3.comp_sub_left x
    refine (h4.const_mul (M / (2 * t) * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (1 / (4 * t)))).congr
      (ae_of_all _ fun w => ?_)
    simp only [bound]; ring
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun w => K t (z - w) * f w) volume :=
    Filter.Eventually.of_forall fun z => (by unfold K; fun_prop : Continuous (fun w => K t (z - w) * f w)).aestronglyMeasurable
  have hF_int : Integrable (fun w => K t (x - w) * f w) := by
    have h := (integrable_K_mul ht hcont hb x).comp_sub_left x
    simpa using h
  have hF'_meas : AEStronglyMeasurable (fun w => Kx t (x - w) * f w) volume :=
    (by unfold Kx K; fun_prop : Continuous (fun w => Kx t (x - w) * f w)).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂volume, ∀ z ∈ Metric.ball x 1, ‖Kx t (z - w) * f w‖ ≤ bound w := by
    refine ae_of_all _ fun w z hz => ?_
    have hzx : |z - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    have habs : |z - w| ≤ |x - w| + 1 := by
      have : z - w = (z - x) + (x - w) := by ring
      rw [this]; linarith [abs_add_le (z - x) (x - w)]
    have hsq : (x - w) ^ 2 / 2 - 1 ≤ (z - w) ^ 2 := by
      have h1 : (z - x) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hzx.le]
      have h2 : (x - w) ^ 2 ≤ 2 * (z - w) ^ 2 + 2 * (z - x) ^ 2 := by
        have : 0 ≤ ((z - w) + (z - x)) ^ 2 + ((z - w) - (z - x)) ^ 2 - 2 * (z - w) ^ 2 - 2 * (z - x) ^ 2 := by
          linarith [sq_nonneg ((z - w) + (z - x))]
        nlinarith [sq_nonneg ((z - w) - (x - w) + (z - x)), sq_nonneg ((z - w) + (z - x))]
      linarith
    have hexp : Real.exp (-((z - w) ^ 2) / (4 * t)) ≤ Real.exp (1 / (4 * t)) * Real.exp (-(1 / (8 * t)) * (x - w) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : -((z - w) ^ 2) ≤ 1 - (x - w) ^ 2 / 2 := by linarith
      have h2 : -((z - w) ^ 2) / (4 * t) ≤ (1 - (x - w) ^ 2 / 2) / (4 * t) := by gcongr
      calc -((z - w) ^ 2) / (4 * t) ≤ (1 - (x - w) ^ 2 / 2) / (4 * t) := h2
        _ = 1 / (4 * t) + -(1 / (8 * t)) * (x - w) ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_mul]
    unfold Kx K
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t),
        abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (4 * Real.pi * t)),
        abs_of_pos (Real.exp_pos _)]
    calc |z - w| / (2 * t) * (1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-((z - w) ^ 2) / (4 * t))) * |f w|
        ≤ (|x - w| + 1) / (2 * t) * (1 / Real.sqrt (4 * Real.pi * t) *
            (Real.exp (1 / (4 * t)) * Real.exp (-(1 / (8 * t)) * (x - w) ^ 2))) * M := by
          gcongr; exact hb w
      _ = bound w := by simp only [bound]; ring
  have h_diff : ∀ᵐ w ∂volume, ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun u => K t (u - w) * f w) (Kx t (z - w) * f w) z := by
    refine ae_of_all _ fun w z _ => ?_
    have h1 := (hasDerivAt_K_y ht (z - w)).comp z ((hasDerivAt_id z).sub_const w)
    simpa using h1.mul_const (f w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

lemma hasDerivAt_heat_x_of_deriv {f f' : ℝ → ℝ} {t M M' : ℝ} (ht : 0 < t)
    (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M)
    (hd : ∀ y, HasDerivAt f (f' y) y) (hcont' : Continuous f') (hb' : ∀ y, |f' y| ≤ M') (x : ℝ) :
    HasDerivAt (fun z => heat f z t) (heat f' x t) x := by
  have hM' : 0 ≤ M' := le_trans (abs_nonneg _) (hb' 0)
  have hrew : (fun z => heat f z t) = fun z => ∫ y, K t y * f (z - y) := by
    ext z; unfold heat; rw [if_pos ht]
  rw [hrew]
  unfold heat; rw [if_pos ht]
  have hbound_int : Integrable (fun y => M' * K t y) := (integrable_K ht).const_mul M'
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun y => K t y * f (z - y)) volume :=
    Filter.Eventually.of_forall fun z => (integrable_K_mul ht hcont hb z).aestronglyMeasurable
  have hF_int : Integrable (fun y => K t y * f (x - y)) := integrable_K_mul ht hcont hb x
  have hF'_meas : AEStronglyMeasurable (fun y => K t y * f' (x - y)) volume :=
    (integrable_K_mul ht hcont' hb' x).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball x 1, ‖K t y * f' (z - y)‖ ≤ M' * K t y := by
    refine ae_of_all _ fun y z _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_pos ht y), mul_comm M']
    exact mul_le_mul_of_nonneg_left (hb' _) (K_pos ht y).le
  have h_diff : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun u => K t y * f (u - y)) (K t y * f' (z - y)) z := by
    refine ae_of_all _ fun y z _ => ?_
    have h1 := (hd (z - y)).comp z ((hasDerivAt_id z).sub_const y)
    simpa using h1.const_mul (K t y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

lemma heatX_eq_heat_deriv {f f' : ℝ → ℝ} {t M M' : ℝ} (ht : 0 < t)
    (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M)
    (hd : ∀ y, HasDerivAt f (f' y) y) (hcont' : Continuous f') (hb' : ∀ y, |f' y| ≤ M') (x : ℝ) :
    heatX f x t = heat f' x t :=
  (hasDerivAt_heat_x ht hcont hb x).unique (hasDerivAt_heat_x_of_deriv ht hcont hb hd hcont' hb' x)

lemma hasDerivAt_heat_t {f f' : ℝ → ℝ} {t M M' : ℝ} (ht : 0 < t)
    (hcont : Continuous f) (hb : ∀ y, |f y| ≤ M)
    (hd : ∀ y, HasDerivAt f (f' y) y) (hcont' : Continuous f') (hb' : ∀ y, |f' y| ≤ M') (x : ℝ) :
    HasDerivAt (fun s => heat f x s) (heatX f' x t) t := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0)
  have h1 : HasDerivAt (fun s => ∫ y, K s y * f (x - y)) (∫ y, Kxx t y * f (x - y)) t := by
    let bound : ℝ → ℝ := fun y =>
      M * (y ^ 2 / (4 * (t / 2) ^ 2) + 1 / (2 * (t / 2))) *
        (1 / Real.sqrt (4 * Real.pi * (t / 2))) * Real.exp (-(1 / (4 * (2 * t))) * y ^ 2)
    have hbound_int : Integrable bound := by
      have ha : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-(1 / (4 * (2 * t))) * y ^ 2)) :=
        integrable_sq_mul_exp (by positivity)
      have hb_int : Integrable (fun y : ℝ => Real.exp (-(1 / (4 * (2 * t))) * y ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have hc := (ha.const_mul (M / (4 * (t / 2) ^ 2) * (1 / Real.sqrt (4 * Real.pi * (t / 2))))).add
        (hb_int.const_mul (M / (2 * (t / 2)) * (1 / Real.sqrt (4 * Real.pi * (t / 2)))))
      refine hc.congr (ae_of_all _ fun y => ?_); simp only [bound, Pi.add_apply]; ring
    have hs_mem : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun y => K s y * f (x - y)) volume := by
      filter_upwards [hs_mem] with s hs
      exact (integrable_K_mul (by linarith [hs.1]) hcont hb x).aestronglyMeasurable
    have hF_int : Integrable (fun y => K t y * f (x - y)) := integrable_K_mul ht hcont hb x
    have hF'_meas : AEStronglyMeasurable (fun y => Kxx t y * f (x - y)) volume :=
      (by unfold Kxx K; fun_prop : Continuous (fun y => Kxx t y * f (x - y))).aestronglyMeasurable
    have h_bound : ∀ᵐ y ∂volume, ∀ s ∈ Ioo (t / 2) (2 * t), ‖Kxx s y * f (x - y)‖ ≤ bound y := by
      refine ae_of_all _ fun y s ⟨hs1, hs2⟩ => ?_
      have hspos : 0 < s := by linarith
      rw [Real.norm_eq_abs, abs_mul]
      unfold Kxx K
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (4 * Real.pi * s)),
          abs_of_pos (Real.exp_pos _)]
      have htri : |y ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| ≤ y ^ 2 / (4 * (t / 2) ^ 2) + 1 / (2 * (t / 2)) := by
        calc |y ^ 2 / (4 * s ^ 2) - 1 / (2 * s)|
            ≤ |y ^ 2 / (4 * s ^ 2)| + |1 / (2 * s)| := abs_sub _ _
          _ = y ^ 2 / (4 * s ^ 2) + 1 / (2 * s) := by
              rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
          _ ≤ y ^ 2 / (4 * (t / 2) ^ 2) + 1 / (2 * (t / 2)) := by gcongr
      have hsq_pos : 0 < Real.sqrt (4 * Real.pi * (t / 2)) := Real.sqrt_pos.mpr (by positivity)
      have hinv : 1 / Real.sqrt (4 * Real.pi * s) ≤ 1 / Real.sqrt (4 * Real.pi * (t / 2)) :=
        one_div_le_one_div_of_le hsq_pos (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
      have hexp : Real.exp (-(y ^ 2) / (4 * s)) ≤ Real.exp (-(1 / (4 * (2 * t))) * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        have h1 : (1 / (4 * (2 * t))) ≤ 1 / (4 * s) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : (1 / (4 * (2 * t))) * y ^ 2 ≤ (1 / (4 * s)) * y ^ 2 := by gcongr
        have h3 : -(y ^ 2) / (4 * s) = -(1 / (4 * s)) * y ^ 2 := by ring
        linarith
      calc |y ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| * (1 / Real.sqrt (4 * Real.pi * s) * Real.exp (-(y ^ 2) / (4 * s))) * |f (x - y)|
          ≤ (y ^ 2 / (4 * (t / 2) ^ 2) + 1 / (2 * (t / 2))) *
              (1 / Real.sqrt (4 * Real.pi * (t / 2)) * Real.exp (-(1 / (4 * (2 * t))) * y ^ 2)) * M := by
            gcongr; exact hb _
        _ = bound y := by simp only [bound]; ring
    have h_diff : ∀ᵐ y ∂volume, ∀ s ∈ Ioo (t / 2) (2 * t),
        HasDerivAt (fun u => K u y * f (x - y)) (Kxx s y * f (x - y)) s := by
      refine ae_of_all _ fun y s ⟨hs1, _⟩ => (hasDerivAt_K_t (by linarith) y).mul_const (f (x - y))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have h2 : HasDerivAt (fun z => heatX f z t) (∫ y, Kxx t y * f (x - y)) x := by
    have hrew : (fun z => heatX f z t) = fun z => ∫ w, Kx t (z - w) * f w := by
      ext z; unfold heatX; rw [if_pos ht]
      simpa using (MeasureTheory.integral_sub_left_eq_self (fun y => Kx t y * f (z - y)) volume z).symm
    have hrew2 : (∫ y, Kxx t y * f (x - y)) = ∫ w, Kxx t (x - w) * f w := by
      simpa using (MeasureTheory.integral_sub_left_eq_self (fun y => Kxx t y * f (x - y)) volume x).symm
    rw [hrew, hrew2]
    let bound : ℝ → ℝ := fun w =>
      M * (((|x - w| + 1) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) *
        (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (1 / (4 * t)) * Real.exp (-(1 / (8 * t)) * (x - w) ^ 2))
    have hbound_int : Integrable bound := by
      have ha : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-(1 / (8 * t)) * u ^ 2)) :=
        integrable_sq_mul_exp (by positivity)
      have hb1 : Integrable (fun u : ℝ => |u| * Real.exp (-(1 / (8 * t)) * u ^ 2)) :=
        integrable_abs_mul_exp (by positivity)
      have hc : Integrable (fun u : ℝ => Real.exp (-(1 / (8 * t)) * u ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have hd1 : Integrable (fun u : ℝ => ((|u| + 1) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * Real.exp (-(1 / (8 * t)) * u ^ 2)) := by
        have := ((ha.const_mul (1 / (4 * t ^ 2))).add (hb1.const_mul (2 / (4 * t ^ 2)))).add
          (hc.const_mul (1 / (4 * t ^ 2) + 1 / (2 * t)))
        refine this.congr (ae_of_all _ fun u => ?_)
        simp only [Pi.add_apply]
        have : (|u| + 1) ^ 2 = u ^ 2 + 2 * |u| + 1 := by nlinarith [sq_abs u]
        rw [this]; ring
      have hd2 := hd1.comp_sub_left x
      refine (hd2.const_mul (M * (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (1 / (4 * t)))).congr
        (ae_of_all _ fun w => ?_)
      simp only [bound]; ring
    have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun w => Kx t (z - w) * f w) volume :=
      Filter.Eventually.of_forall fun z => (by unfold Kx K; fun_prop : Continuous (fun w => Kx t (z - w) * f w)).aestronglyMeasurable
    have hF_int : Integrable (fun w => Kx t (x - w) * f w) := by
      simpa [sub_sub_cancel] using (integrable_Kx_mul ht hcont hb x).comp_sub_left x
    have hF'_meas : AEStronglyMeasurable (fun w => Kxx t (x - w) * f w) volume :=
      (by unfold Kxx K; fun_prop : Continuous (fun w => Kxx t (x - w) * f w)).aestronglyMeasurable
    have h_bound : ∀ᵐ w ∂volume, ∀ z ∈ Metric.ball x 1, ‖Kxx t (z - w) * f w‖ ≤ bound w := by
      refine ae_of_all _ fun w z hz => ?_
      have hzx : |z - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
      have habs : |z - w| ≤ |x - w| + 1 := by
        have : z - w = (z - x) + (x - w) := by ring
        rw [this]; linarith [abs_add_le (z - x) (x - w)]
      have hsq_le : (z - w) ^ 2 ≤ (|x - w| + 1) ^ 2 := by
        have : |z - w| ^ 2 ≤ (|x - w| + 1) ^ 2 := by nlinarith [abs_nonneg (z - w), abs_nonneg (x - w)]
        simpa [sq_abs] using this
      have hsq : (x - w) ^ 2 / 2 - 1 ≤ (z - w) ^ 2 := by
        have h1 : (z - x) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hzx.le]
        have h2 : (x - w) ^ 2 ≤ 2 * (z - w) ^ 2 + 2 * (z - x) ^ 2 := by
          nlinarith [sq_nonneg ((z - w) - (x - w) + (z - x)), sq_nonneg ((z - w) + (z - x))]
        linarith
      have hexp : Real.exp (-((z - w) ^ 2) / (4 * t)) ≤ Real.exp (1 / (4 * t)) * Real.exp (-(1 / (8 * t)) * (x - w) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : -((z - w) ^ 2) ≤ 1 - (x - w) ^ 2 / 2 := by linarith
        have h2 : -((z - w) ^ 2) / (4 * t) ≤ (1 - (x - w) ^ 2 / 2) / (4 * t) := by gcongr
        calc -((z - w) ^ 2) / (4 * t) ≤ (1 - (x - w) ^ 2 / 2) / (4 * t) := h2
          _ = 1 / (4 * t) + -(1 / (8 * t)) * (x - w) ^ 2 := by ring
      rw [Real.norm_eq_abs, abs_mul]
      unfold Kxx K
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (4 * Real.pi * t)),
          abs_of_pos (Real.exp_pos _)]
      have htri : |(z - w) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| ≤ (|x - w| + 1) ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
        calc |(z - w) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)|
            ≤ |(z - w) ^ 2 / (4 * t ^ 2)| + |1 / (2 * t)| := abs_sub _ _
          _ = (z - w) ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
              rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
          _ ≤ (|x - w| + 1) ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by gcongr
      calc |(z - w) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| *
              (1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-((z - w) ^ 2) / (4 * t))) * |f w|
          ≤ ((|x - w| + 1) ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) *
              (1 / Real.sqrt (4 * Real.pi * t) * (Real.exp (1 / (4 * t)) * Real.exp (-(1 / (8 * t)) * (x - w) ^ 2))) * M := by
            gcongr; exact hb w
        _ = bound w := by simp only [bound]; ring
    have h_diff : ∀ᵐ w ∂volume, ∀ z ∈ Metric.ball x 1,
        HasDerivAt (fun u => Kx t (u - w) * f w) (Kxx t (z - w) * f w) z := by
      refine ae_of_all _ fun w z _ => ?_
      have h1 := (hasDerivAt_Kx_y ht (z - w)).comp z ((hasDerivAt_id z).sub_const w)
      simpa using h1.mul_const (f w)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq : (fun z => heatX f z t) = fun z => heat f' z t :=
    funext fun z => heatX_eq_heat_deriv ht hcont hb hd hcont' hb' z
  rw [heq] at h2
  have h3 := hasDerivAt_heat_x ht hcont' hb' x
  have hval : (∫ y, Kxx t y * f (x - y)) = heatX f' x t := h2.unique h3
  rw [hval] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  simp [heat, mem_Ioi.mp hs]

-- Section 4: Duhamel integral operator

noncomputable def duhamel (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, heat (fun y => f y s) x (t - s)

noncomputable def duhamelX (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, heatX (fun y => f y s) x (t - s)

lemma intervalIntegrable_inv_sqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => 1 / Real.sqrt (Real.pi * (t - s))) volume 0 t := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    have := (h1.comp_sub_left t).symm
    simpa using this
  have h3 := h2.const_mul (1 / Real.sqrt Real.pi)
  refine h3.congr_ae ?_
  rw [Set.uIoc_of_le ht]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s ⟨_, hst⟩ => ?_)
  dsimp only
  have hts : 0 ≤ t - s := by linarith
  rw [Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hts, ← Real.sqrt_eq_rpow]
  ring

lemma intervalIntegral_inv_sqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, 1 / Real.sqrt (Real.pi * (t - s)) = 2 * Real.sqrt t / Real.sqrt Real.pi := by
  have hrew : ∫ s in (0 : ℝ)..t, 1 / Real.sqrt (Real.pi * (t - s)) =
      ∫ s in (0 : ℝ)..t, (1 / Real.sqrt Real.pi) * (t - s) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht]
    refine ae_of_all _ fun s hs => ?_
    have hts : 0 ≤ t - s := by linarith [hs.2]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg hts, ← Real.sqrt_eq_rpow]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun r => r ^ (-(1 / 2 : ℝ))) t]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hhalf, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
  ring

lemma intervalIntegral_inv_sqrt_exp_le {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s) ≤
      (3 / Real.sqrt lam) * Real.exp (lam * t) := by
  have hrew : (fun s => (1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s)) =
      fun s => Real.exp (lam * t) * ((1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (-lam * (t - s))) := by
    ext s; rw [← mul_assoc, mul_comm (Real.exp (lam * t)), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub : ∫ s in (0 : ℝ)..t, (1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (-lam * (t - s)) =
      ∫ r in (0 : ℝ)..t, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r) := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun r => (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r)) (a := (0 : ℝ)) (b := t) t
  rw [hsub]
  have hint_r : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun r => (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r)) volume a b := fun a b ha hab => by
    have hbase : IntervalIntegrable (fun r => 1 / Real.sqrt (Real.pi * r)) volume 0 b := by
      have := ((intervalIntegrable_inv_sqrt_sub (le_trans ha hab)).comp_sub_left b).symm
      simpa using this
    have hbase' : IntervalIntegrable (fun r => 1 / Real.sqrt (Real.pi * r)) volume a b :=
      hbase.mono_set (Set.uIcc_subset_uIcc (by simp [ha, hab, le_trans ha hab]) (by simp [ha, hab, le_trans ha hab]))
    refine hbase'.mul_continuousOn (by fun_prop)
  have hbound : ∫ r in (0 : ℝ)..t, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r) ≤ 3 / Real.sqrt lam := by
    let c := min t (1 / lam)
    have hc0 : 0 ≤ c := le_min ht (by positivity)
    have hct : c ≤ t := min_le_left _ _
    have hcl : c ≤ 1 / lam := min_le_right _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_r 0 c le_rfl hc0) (hint_r c t hc0 hct)]
    have hpart1 : ∫ r in (0 : ℝ)..c, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r) ≤ 2 / Real.sqrt lam := by
      have hle : ∫ r in (0 : ℝ)..c, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r) ≤
          ∫ r in (0 : ℝ)..c, 1 / Real.sqrt (Real.pi * r) := by
        refine intervalIntegral.integral_mono_on hc0 (hint_r 0 c le_rfl hc0) ?_ (fun r hr => ?_)
        · have := ((intervalIntegrable_inv_sqrt_sub hc0).comp_sub_left c).symm
          simpa using this
        · have hexp : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
          calc (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r)
              ≤ (1 / Real.sqrt (Real.pi * r)) * 1 := by gcongr
            _ = 1 / Real.sqrt (Real.pi * r) := mul_one _
      have heval : ∫ r in (0 : ℝ)..c, 1 / Real.sqrt (Real.pi * r) = 2 * Real.sqrt c / Real.sqrt Real.pi := by
        have := intervalIntegral.integral_comp_sub_left (a := 0) (b := c) (fun r => 1 / Real.sqrt (Real.pi * r)) c
        simp only [sub_self, sub_zero] at this
        rw [← this, intervalIntegral_inv_sqrt_sub hc0]
      rw [heval] at hle
      have hsqc : Real.sqrt c ≤ 1 / Real.sqrt lam := by
        calc Real.sqrt c ≤ Real.sqrt (1 / lam) := Real.sqrt_le_sqrt hcl
          _ = 1 / Real.sqrt lam := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hpi1 : 1 ≤ Real.sqrt Real.pi := by
        rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
      calc ∫ r in (0 : ℝ)..c, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r)
          ≤ 2 * Real.sqrt c / Real.sqrt Real.pi := hle
        _ ≤ 2 * (1 / Real.sqrt lam) / 1 := by gcongr
        _ = 2 / Real.sqrt lam := by ring
    have hpart2 : ∫ r in c..t, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r) ≤ 1 / Real.sqrt lam := by
      by_cases hle_t : t ≤ 1 / lam
      · have hceq : c = t := min_eq_left hle_t
        rw [hceq, intervalIntegral.integral_same]
        positivity
      · push_neg at hle_t
        have hceq : c = 1 / lam := min_eq_right hle_t.le
        rw [hceq]
        have hle : ∫ r in (1 / lam)..t, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r) ≤
            ∫ r in (1 / lam)..t, Real.sqrt lam * Real.exp (-lam * r) := by
          refine intervalIntegral.integral_mono_on hle_t.le (hint_r (1 / lam) t (by positivity) hle_t.le)
            (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr => ?_)
          have hr1 : 1 / lam ≤ r := hr.1
          have hsq : 1 / Real.sqrt lam ≤ Real.sqrt r := by
            rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
            exact Real.sqrt_le_sqrt hr1
          have hpi1 : 1 ≤ Real.sqrt Real.pi := by
            rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
          have hinv : 1 / Real.sqrt (Real.pi * r) ≤ Real.sqrt lam := by
            rw [Real.sqrt_mul Real.pi_pos.le]
            have h1 : 1 / Real.sqrt lam ≤ Real.sqrt Real.pi * Real.sqrt r := by
              calc 1 / Real.sqrt lam ≤ Real.sqrt r := hsq
                _ = 1 * Real.sqrt r := (one_mul _).symm
                _ ≤ Real.sqrt Real.pi * Real.sqrt r := by gcongr
            have hpos : 0 < 1 / Real.sqrt lam := by positivity
            calc 1 / (Real.sqrt Real.pi * Real.sqrt r) ≤ 1 / (1 / Real.sqrt lam) :=
                  one_div_le_one_div_of_le hpos h1
              _ = Real.sqrt lam := one_div_one_div _
          gcongr
        have heval : ∫ r in (1 / lam)..t, Real.sqrt lam * Real.exp (-lam * r) ≤ 1 / Real.sqrt lam := by
          have hd : ∀ r ∈ Set.uIcc (1 / lam) t,
              HasDerivAt (fun r => -(1 / Real.sqrt lam) * Real.exp (-lam * r))
                (Real.sqrt lam * Real.exp (-lam * r)) r := fun r _ => by
            have h1 : HasDerivAt (fun r => -lam * r) (-lam) r := by
              simpa using (hasDerivAt_id r).const_mul (-lam)
            have h2 := (h1.exp).const_mul (-(1 / Real.sqrt lam))
            refine h2.congr_deriv ?_
            have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
            have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
            calc -(1 / Real.sqrt lam) * (Real.exp (-lam * r) * -lam)
                = -(1 / Real.sqrt lam) * (Real.exp (-lam * r) * -(Real.sqrt lam * Real.sqrt lam)) := by rw [hsq]
              _ = Real.sqrt lam * Real.exp (-lam * r) := by first | (field_simp [hne]; ring) | field_simp [hne] | ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
          have h1 : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
          have h2 : Real.exp (-lam * (1 / lam)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [div_pos zero_lt_one hlam])
          have h3 : 0 ≤ 1 / Real.sqrt lam := by positivity
          nlinarith
        exact le_trans hle heval
    calc (∫ r in (0 : ℝ)..c, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r)) +
          (∫ r in c..t, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r))
        ≤ 2 / Real.sqrt lam + 1 / Real.sqrt lam := add_le_add hpart1 hpart2
      _ = 3 / Real.sqrt lam := by ring
  calc Real.exp (lam * t) * ∫ r in (0 : ℝ)..t, (1 / Real.sqrt (Real.pi * r)) * Real.exp (-lam * r)
      ≤ Real.exp (lam * t) * (3 / Real.sqrt lam) := by gcongr
    _ = (3 / Real.sqrt lam) * Real.exp (lam * t) := mul_comm _ _

lemma intervalIntegral_exp_le {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (lam * s) ≤ (1 / lam) * Real.exp (lam * t) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s => (1 / lam) * Real.exp (lam * s)) (Real.exp (lam * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun s => lam * s) lam s := by
      simpa using (hasDerivAt_id s).const_mul lam
    have h2 := (h1.exp).const_mul (1 / lam)
    refine h2.congr_deriv ?_
    rw [one_div, mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h0 : 0 ≤ (1 / lam) * Real.exp (lam * 0) := by positivity
  linarith

lemma duhamel_periodic {f : ℝ → ℝ → ℝ} {P : ℝ}
    (hper : ∀ s, Function.Periodic (fun x => f x s) P) (t : ℝ) :
    Function.Periodic (fun x => duhamel f x t) P := by
  intro x
  unfold duhamel
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact heat_periodic (hper s) (t - s) x

lemma duhamelX_periodic {f : ℝ → ℝ → ℝ} {P : ℝ}
    (hper : ∀ s, Function.Periodic (fun x => f x s) P) (t : ℝ) :
    Function.Periodic (fun x => duhamelX f x t) P := by
  intro x
  unfold duhamelX
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact heatX_periodic (hper s) (t - s) x

lemma intervalIntegrable_heat {f : ℝ → ℝ → ℝ} {P T M : ℝ} (hP : 0 < P) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hper : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f x s) P)
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => heat (fun y => f y s) x (t - s)) volume 0 t := by
  have hc := continuousOn_heat_param hP hT hcont hper hb
  have hc1 : ContinuousOn (fun s => heat (fun y => f y s) x (t - s)) (Icc 0 t) :=
    hc.comp (f := fun s : ℝ => (x, s, t - s)) (Continuous.continuousOn (by fun_prop))
      (fun s hs => ⟨trivial, ⟨hs.1, le_trans hs.2 ht.2⟩, sub_nonneg.mpr hs.2⟩)
  exact hc1.intervalIntegrable_of_Icc ht.1

lemma intervalIntegrable_heatX {f : ℝ → ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => heatX (fun y => f y s) x (t - s)) volume 0 t := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0 0 (left_mem_Icc.mpr hT))
  have hdom : IntervalIntegrable (fun s => M * (1 / Real.sqrt (Real.pi * (t - s)))) volume 0 t :=
    (intervalIntegrable_inv_sqrt_sub ht.1).const_mul M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hdom ⊢
  have hc := continuousOn_heatX_pos hT hcont hb
  have hmeas : AEStronglyMeasurable (fun s => heatX (fun y => f y s) x (t - s)) (volume.restrict (Ioc 0 t)) := by
    have hcont_Ioo : ContinuousOn (fun s => heatX (fun y => f y s) x (t - s)) (Ioo 0 t) :=
      hc.comp (f := fun s : ℝ => (x, s, t - s)) (Continuous.continuousOn (by fun_prop))
        (fun s hs => ⟨trivial, ⟨hs.1.le, le_trans hs.2.le ht.2⟩, sub_pos.mpr hs.2⟩)
    have hae : (Ioo (0 : ℝ) t : Set ℝ) =ᵐ[volume] Ioc 0 t := Ioo_ae_eq_Ioc
    rw [← Measure.restrict_congr_set hae]
    exact hcont_Ioo.aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s ⟨hs0, hst⟩ => ?_)
  rcases eq_or_lt_of_le hst with rfl | hst'
  · simp [heatX]
  · have hfc : Continuous (fun y => f y s) :=
      hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hs0.le, le_trans hst ht.2⟩)
    have hb1 := heatX_bound (sub_pos.mpr hst') hfc (fun y => hb y s ⟨hs0.le, le_trans hst ht.2⟩) x
    rw [Real.norm_eq_abs]
    linarith [show M / Real.sqrt (Real.pi * (t - s)) = M * (1 / Real.sqrt (Real.pi * (t - s))) by ring]

lemma continuousOn_duhamel {f : ℝ → ℝ → ℝ} {P T M : ℝ} (hP : 0 < P) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hper : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f x s) P)
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ => duhamel f p.1 p.2) (univ ×ˢ Icc 0 T) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0 0 (left_mem_Icc.mpr hT))
  have hrew : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) T,
      duhamel f p.1 p.2 = p.2 * ∫ θ in Ioc (0 : ℝ) 1, heat (fun y => f y (p.2 * θ)) p.1 (p.2 * (1 - θ)) := by
    rintro ⟨x, t⟩ ⟨_, ht0, htT⟩
    unfold duhamel
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp
    · rw [← intervalIntegral.integral_of_le zero_le_one]
      have h1 := intervalIntegral.integral_comp_mul_left
        (fun s => heat (fun y => f y s) x (t - s)) (a := (0 : ℝ)) (b := 1) htpos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at h1
      have h2 : ∫ θ in (0 : ℝ)..1, heat (fun y => f y (t * θ)) x (t - t * θ) =
          t⁻¹ * ∫ s in (0 : ℝ)..t, heat (fun y => f y s) x (t - s) := h1
      have h3 : ∫ s in (0 : ℝ)..t, heat (fun y => f y s) x (t - s) =
          t * ∫ θ in (0 : ℝ)..1, heat (fun y => f y (t * θ)) x (t * (1 - θ)) := by
        have h4 : (fun θ => heat (fun y => f y (t * θ)) x (t * (1 - θ))) =
            fun θ => heat (fun y => f y (t * θ)) x (t - t * θ) := by ext θ; ring_nf
        rw [h4, h2, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
      exact h3
  have hc_int : ContinuousOn
      (fun p : ℝ × ℝ => ∫ θ in Ioc (0 : ℝ) 1, heat (fun y => f y (p.2 * θ)) p.1 (p.2 * (1 - θ)))
      (univ ×ˢ Icc 0 T) := by
    have hch := continuousOn_heat_param hP hT hcont hper hb
    refine continuousOn_of_dominated ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)) ?_
    · rintro ⟨x, t⟩ ⟨_, ht0, htT⟩
      have hcθ : ContinuousOn (fun θ => heat (fun y => f y (t * θ)) x (t * (1 - θ))) (Icc 0 1) :=
        hch.comp (f := fun θ : ℝ => (x, t * θ, t * (1 - θ))) (Continuous.continuousOn (by fun_prop))
          (fun θ hθ => ⟨trivial, (tri_mem ht0 htT hθ.1 hθ.2).1, (tri_mem ht0 htT hθ.1 hθ.2).2⟩)
      exact (hcθ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · rintro ⟨x, t⟩ ⟨_, ht0, htT⟩
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ ⟨hθ0, hθ1⟩ => ?_)
      have hts : t * θ ∈ Icc (0 : ℝ) T := ⟨by nlinarith, by nlinarith⟩
      have hfc : Continuous (fun y => f y (t * θ)) :=
        hcont.comp_continuous (Continuous.prodMk_left (t * θ)) (fun y => ⟨trivial, hts⟩)
      rw [Real.norm_eq_abs]
      exact heat_bound hfc (fun y => hb y (t * θ) hts) x
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ ⟨hθ0, hθ1⟩ => ?_)
      exact hch.comp (f := fun p : ℝ × ℝ => (p.1, p.2 * θ, p.2 * (1 - θ))) (Continuous.continuousOn (by fun_prop))
        (fun p hp => ⟨trivial, (tri_mem hp.2.1 hp.2.2 hθ0.le hθ1).1, (tri_mem hp.2.1 hp.2.2 hθ0.le hθ1).2⟩)
  exact (continuous_snd.continuousOn.mul hc_int).congr hrew

lemma continuousOn_duhamelX {f : ℝ → ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ => duhamelX f p.1 p.2) (univ ×ˢ Icc 0 T) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0 0 (left_mem_Icc.mpr hT))
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p θ =>
    if 0 < p.2 ∧ θ < 1 then p.2 * heatX (fun y => f y (p.2 * θ)) p.1 (p.2 * (1 - θ)) else 0
  have hrew : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) T, duhamelX f p.1 p.2 = ∫ θ in Ioc (0 : ℝ) 1, F p θ := by
    rintro ⟨x, t⟩ ⟨_, ht0, htT⟩
    unfold duhamelX
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp [F]
    · rw [← intervalIntegral.integral_of_le zero_le_one]
      have h1 := intervalIntegral.integral_comp_mul_left
        (fun s => heatX (fun y => f y s) x (t - s)) (a := (0 : ℝ)) (b := 1) htpos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at h1
      have h3 : ∫ s in (0 : ℝ)..t, heatX (fun y => f y s) x (t - s) =
          t * ∫ θ in (0 : ℝ)..1, heatX (fun y => f y (t * θ)) x (t * (1 - θ)) := by
        have h4 : (fun θ => heatX (fun y => f y (t * θ)) x (t * (1 - θ))) =
            fun θ => heatX (fun y => f y (t * θ)) x (t - t * θ) := by ext θ; ring_nf
        rw [h4, h1, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
      rw [h3, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one]
      have hne : ∀ᵐ θ ∂volume, θ ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with θ hθ1 hmem
      simp [F, htpos, lt_of_le_of_ne hmem.2 hθ1]
  have hbound_int : IntegrableOn (fun θ : ℝ => M * Real.sqrt T * (1 / Real.sqrt (Real.pi * (1 - θ)))) (Ioc 0 1) := by
    have h1 := (intervalIntegrable_inv_sqrt_sub zero_le_one).const_mul (M * Real.sqrt T)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1
  have hch := continuousOn_heatX_pos hT hcont hb
  have hc_int : ContinuousOn (fun p : ℝ × ℝ => ∫ θ in Ioc (0 : ℝ) 1, F p θ) (univ ×ˢ Icc 0 T) := by
    refine continuousOn_of_dominated ?_ ?_ hbound_int ?_
    · rintro ⟨x, t⟩ ⟨_, ht0, htT⟩
      have hae : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 1 := Ioo_ae_eq_Ioc
      rw [← Measure.restrict_congr_set hae]
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · have : F (x, 0) = fun _ => 0 := by ext θ; simp [F]
        rw [this]; exact aestronglyMeasurable_const
      · have hcθ : ContinuousOn (fun θ => F (x, t) θ) (Ioo 0 1) := by
          have hc1 : ContinuousOn (fun θ => t * heatX (fun y => f y (t * θ)) x (t * (1 - θ))) (Ioo 0 1) :=
            continuousOn_const.mul (hch.comp (f := fun θ : ℝ => (x, t * θ, t * (1 - θ))) (Continuous.continuousOn (by fun_prop))
              (fun θ hθ => ⟨trivial, (tri_mem' htpos htT hθ.1.le hθ.2).1, (tri_mem' htpos htT hθ.1.le hθ.2).2⟩))
          exact hc1.congr (fun θ hθ => by simp [F, htpos, hθ.2])
        exact hcθ.aestronglyMeasurable measurableSet_Ioo
    · rintro ⟨x, t⟩ ⟨_, ht0, htT⟩
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun θ ⟨hθ0, hθ1⟩ => ?_)
      simp only [F]
      split_ifs with hcond
      · rcases hcond with ⟨htpos, hθlt⟩
        have hts : t * θ ∈ Icc (0 : ℝ) T := ⟨by nlinarith, by nlinarith⟩
        have hfc : Continuous (fun y => f y (t * θ)) :=
          hcont.comp_continuous (Continuous.prodMk_left (t * θ)) (fun y => ⟨trivial, hts⟩)
        have hb1 := heatX_bound (by nlinarith : 0 < t * (1 - θ)) hfc (fun y => hb y (t * θ) hts) x
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos htpos]
        calc t * |heatX (fun y => f y (t * θ)) x (t * (1 - θ))|
            ≤ t * (M / Real.sqrt (Real.pi * (t * (1 - θ)))) := by gcongr
          _ = M * Real.sqrt t * (1 / Real.sqrt (Real.pi * (1 - θ))) := by
              rw [show Real.pi * (t * (1 - θ)) = t * (Real.pi * (1 - θ)) by ring,
                  Real.sqrt_mul htpos.le]
              have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
              have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
              have hne2 : Real.sqrt (Real.pi * (1 - θ)) ≠ 0 :=
                (Real.sqrt_pos.mpr (by nlinarith [Real.pi_pos])).ne'
              calc t * (M / (Real.sqrt t * Real.sqrt (Real.pi * (1 - θ))))
                  = (Real.sqrt t * Real.sqrt t) * (M / (Real.sqrt t * Real.sqrt (Real.pi * (1 - θ)))) := by rw [hsq]
                _ = M * Real.sqrt t * (1 / Real.sqrt (Real.pi * (1 - θ))) := by field_simp [hne, hne2]
          _ ≤ M * Real.sqrt T * (1 / Real.sqrt (Real.pi * (1 - θ))) := by
              gcongr
      · rw [norm_zero]; positivity
    · have hae : ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) 1)), θ ∈ Ioo (0 : ℝ) 1 := by
        have hne : ∀ᵐ θ ∂volume, θ ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne] with θ hθ1 ⟨h0, h1⟩
        exact ⟨h0, lt_of_le_of_ne h1 hθ1⟩
      filter_upwards [hae] with θ ⟨hθ0, hθ1⟩
      intro ⟨x₀, t₀⟩ ⟨_, ht₀0, ht₀T⟩
      rcases eq_or_lt_of_le ht₀0 with rfl | ht₀pos
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have h1θ : 0 < Real.sqrt (Real.pi * (1 - θ)) := Real.sqrt_pos.mpr (by nlinarith [Real.pi_pos])
        let δ := (ε * Real.sqrt (Real.pi * (1 - θ)) / (M + 1)) ^ 2
        have hδ : 0 < δ := by positivity
        refine ⟨δ, hδ, fun ⟨x, t⟩ ⟨_, ht0, htT⟩ hdist => ?_⟩
        simp only [Real.dist_eq, F, lt_irrefl, false_and, ↓reduceIte, sub_zero]
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · simp [hε]
        · rw [if_pos ⟨htpos, hθ1⟩, abs_mul, abs_of_pos htpos]
          have hts : t * θ ∈ Icc (0 : ℝ) T := ⟨by nlinarith, by nlinarith⟩
          have hfc : Continuous (fun y => f y (t * θ)) :=
            hcont.comp_continuous (Continuous.prodMk_left (t * θ)) (fun y => ⟨trivial, hts⟩)
          have hb1 := heatX_bound (by nlinarith : 0 < t * (1 - θ)) hfc (fun y => hb y (t * θ) hts) x
          have ht_lt : t < δ := by
            have := lt_of_le_of_lt (le_max_right _ _) hdist
            simpa [Real.dist_eq, abs_of_pos htpos] using this
          have hsqt : Real.sqrt t < ε * Real.sqrt (Real.pi * (1 - θ)) / (M + 1) := by
            have h1 := Real.sqrt_lt_sqrt htpos.le ht_lt
            rwa [Real.sqrt_sq (by positivity)] at h1
          calc t * |heatX (fun y => f y (t * θ)) x (t * (1 - θ))|
              ≤ t * (M / Real.sqrt (Real.pi * (t * (1 - θ)))) := by gcongr
            _ = M * Real.sqrt t / Real.sqrt (Real.pi * (1 - θ)) := by
                rw [show Real.pi * (t * (1 - θ)) = t * (Real.pi * (1 - θ)) by ring,
                    Real.sqrt_mul htpos.le]
                have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
                have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
                calc t * (M / (Real.sqrt t * Real.sqrt (Real.pi * (1 - θ))))
                    = (Real.sqrt t * Real.sqrt t) * (M / (Real.sqrt t * Real.sqrt (Real.pi * (1 - θ)))) := by rw [hsq]
                  _ = M * Real.sqrt t / Real.sqrt (Real.pi * (1 - θ)) := by field_simp [hne, h1θ.ne']
            _ ≤ (M + 1) * Real.sqrt t / Real.sqrt (Real.pi * (1 - θ)) := by gcongr; linarith
            _ < (M + 1) * (ε * Real.sqrt (Real.pi * (1 - θ)) / (M + 1)) / Real.sqrt (Real.pi * (1 - θ)) := by
                gcongr
            _ = ε := by field_simp [h1θ.ne', (by positivity : M + 1 ≠ 0)]
      · have hnhds : univ ×ˢ Ioc (0 : ℝ) T ∈ 𝓝[univ ×ˢ Icc (0 : ℝ) T] (x₀, t₀) := by
          have hmem : univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (x₀, t₀) :=
            (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht₀pos⟩
          refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hmem) ?_
          rintro ⟨x, t⟩ ⟨⟨_, _, htT⟩, ⟨_, htpos⟩⟩
          exact ⟨trivial, htpos, htT⟩
        have hcpos : ContinuousOn (fun p : ℝ × ℝ => p.2 * heatX (fun y => f y (p.2 * θ)) p.1 (p.2 * (1 - θ)))
            (univ ×ˢ Ioc 0 T) :=
          continuous_snd.continuousOn.mul (hch.comp (f := fun p : ℝ × ℝ => (p.1, p.2 * θ, p.2 * (1 - θ))) (Continuous.continuousOn (by fun_prop))
            (fun p hp => ⟨trivial, (tri_mem' hp.2.1 hp.2.2 hθ0.le hθ1).1, (tri_mem' hp.2.1 hp.2.2 hθ0.le hθ1).2⟩))
        have hcw := (hcpos (x₀, t₀) ⟨trivial, ht₀pos, ht₀T⟩).mono_of_mem_nhdsWithin hnhds
        refine hcw.congr_of_eventuallyEq ?_ (by simp [F, ht₀pos, hθ1])
        filter_upwards [hnhds] with ⟨x, t⟩ ⟨_, htpos, _⟩
        simp [F, htpos, hθ1]
  exact hc_int.congr hrew

lemma hasDerivAt_duhamel_x {f : ℝ → ℝ → ℝ} {P T M : ℝ} (hP : 0 < P) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hper : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f x s) P)
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    HasDerivAt (fun z => duhamel f z t) (duhamelX f x t) x := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb 0 0 (left_mem_Icc.mpr hT))
  unfold duhamel duhamelX
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun s => heat (fun y => f y s) z (t - s))
      (volume.restrict (Set.uIoc 0 t)) :=
    Filter.Eventually.of_forall fun z =>
      (intervalIntegrable_heat hP hT hcont hper hb ht (x := z)).1.aestronglyMeasurable.mono_measure
        (by rw [Set.uIoc_of_le ht.1])
  have hF_int : IntervalIntegrable (fun s => heat (fun y => f y s) x (t - s)) volume 0 t :=
    intervalIntegrable_heat hP hT hcont hper hb ht
  have hF'_meas : AEStronglyMeasurable (fun s => heatX (fun y => f y s) x (t - s))
      (volume.restrict (Set.uIoc 0 t)) :=
    (intervalIntegrable_heatX hT hcont hb ht (x := x)).1.aestronglyMeasurable.mono_measure
      (by rw [Set.uIoc_of_le ht.1])
  have hbound_int : IntervalIntegrable (fun s => M * (1 / Real.sqrt (Real.pi * (t - s)))) volume 0 t :=
    (intervalIntegrable_inv_sqrt_sub ht.1).const_mul M
  have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t → ∀ z ∈ Metric.ball x 1,
      ‖heatX (fun y => f y s) z (t - s)‖ ≤ M * (1 / Real.sqrt (Real.pi * (t - s))) := by
    have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hst hs z _
    rw [Set.uIoc_of_le ht.1] at hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    have hfc : Continuous (fun y => f y s) :=
      hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hs.1.le, le_trans hs.2 ht.2⟩)
    rw [Real.norm_eq_abs]
    have hb1 := heatX_bound hts hfc (fun y => hb y s ⟨hs.1.le, le_trans hs.2 ht.2⟩) z
    linarith [show M / Real.sqrt (Real.pi * (t - s)) = M * (1 / Real.sqrt (Real.pi * (t - s))) by ring]
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t → ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun u => heat (fun y => f y s) u (t - s)) (heatX (fun y => f y s) z (t - s)) z := by
    have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hst hs z _
    rw [Set.uIoc_of_le ht.1] at hs
    have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    have hfc : Continuous (fun y => f y s) :=
      hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hs.1.le, le_trans hs.2 ht.2⟩)
    exact hasDerivAt_heat_x hts hfc (fun y => hb y s ⟨hs.1.le, le_trans hs.2 ht.2⟩) z
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

lemma duhamelX_eq_duhamel_deriv {f fx : ℝ → ℝ → ℝ} {T M M' : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M)
    (hd : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt (fun y => f y s) (fx x s) x)
    (hcont' : ContinuousOn (fun p : ℝ × ℝ => fx p.1 p.2) (univ ×ˢ Icc 0 T))
    (hb' : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |fx x s| ≤ M')
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    duhamelX f x t = duhamel fx x t := by
  unfold duhamelX duhamel
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hst hs
  rw [Set.uIoc_of_le ht.1] at hs
  have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
  have hfc : Continuous (fun y => f y s) :=
    hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
  have hfc' : Continuous (fun y => fx y s) :=
    hcont'.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
  exact heatX_eq_heat_deriv hts hfc (fun y => hb y s hsIcc) (fun y => hd y s hsIcc)
    hfc' (fun y => hb' y s hsIcc) x

lemma hasDerivAt_duhamel_t {f fx : ℝ → ℝ → ℝ} {P T M M' : ℝ} (hP : 0 < P) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T))
    (hper : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f x s) P)
    (hb : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M)
    (hd : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt (fun y => f y s) (fx x s) x)
    (hcont' : ContinuousOn (fun p : ℝ × ℝ => fx p.1 p.2) (univ ×ˢ Icc 0 T))
    (hb' : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |fx x s| ≤ M')
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (x : ℝ) :
    HasDerivAt (fun τ => duhamel f x τ) (f x t + duhamelX fx x t) t := by
  have hM' : 0 ≤ M' := le_trans (abs_nonneg _) (hb' 0 0 (left_mem_Icc.mpr hT))
  have hch := continuousOn_heat_param hP hT hcont hper hb
  have hchX := continuousOn_heatX_pos hT hcont' hb'
  have hftc : ∀ s ∈ Ioo (0 : ℝ) T, ∀ a b : ℝ, 0 < a → a ≤ b →
      heat (fun y => f y s) x b - heat (fun y => f y s) x a =
        ∫ τ in a..b, heatX (fun y => fx y s) x τ := fun s hs a b ha hab => by
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    have hfc : Continuous (fun y => f y s) :=
      hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
    have hfc' : Continuous (fun y => fx y s) :=
      hcont'.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
    have hderiv : ∀ τ ∈ Set.uIcc a b,
        HasDerivAt (fun r => heat (fun y => f y s) x r) (heatX (fun y => fx y s) x τ) τ := fun τ hτ => by
      rw [Set.uIcc_of_le hab] at hτ
      exact hasDerivAt_heat_t (lt_of_lt_of_le ha hτ.1) hfc (fun y => hb y s hsIcc)
        (fun y => hd y s hsIcc) hfc' (fun y => hb' y s hsIcc) x
    have hc_int : IntervalIntegrable (fun τ => heatX (fun y => fx y s) x τ) volume a b := by
      have hcτ : ContinuousOn (fun τ => heatX (fun y => fx y s) x τ) (Icc a b) :=
        hchX.comp (f := fun τ : ℝ => (x, s, τ)) (Continuous.continuousOn (by fun_prop))
          (fun τ hτ => ⟨trivial, hsIcc, lt_of_lt_of_le ha hτ.1⟩)
      exact hcτ.intervalIntegrable_of_Icc hab
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc_int).symm
  -- Show right derivative and left derivative both equal f x t + duhamelX fx x t
  rw [hasDerivAt_iff_tendsto_slope]
  have hnhds_split : 𝓝[≠] t = 𝓝[<] t ⊔ 𝓝[>] t := (nhdsLT_sup_nhdsGT t).symm
  rw [hnhds_split, tendsto_sup]
  -- Continuity of (s, r) ↦ heat (f · s) x r at (t, 0)
  have hcont_t0 : ContinuousWithinAt (fun q : ℝ × ℝ => heat (fun y => f y q.1) x q.2)
      (Icc 0 T ×ˢ Ici 0) (t, 0) :=
    (hch (x, t, 0) ⟨trivial, ⟨ht.1.le, ht.2.le⟩, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩).comp
      ((by fun_prop : Continuous fun q : ℝ × ℝ => (x, q.1, q.2)).continuousWithinAt)
      (fun q hq => ⟨trivial, hq.1, hq.2⟩)
  constructor
  · -- Left derivative: τ → t⁻
    have h1 : Tendsto (fun τ => (t - τ)⁻¹ * ∫ s in τ..t, heat (fun y => f y s) x (t - s))
        (𝓝[<] t) (𝓝 (f x t)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hcw := (Metric.continuousWithinAt_iff.mp hcont_t0) (ε / 2) (by positivity)
      obtain ⟨δ, hδ, hδf⟩ := hcw
      have hev : Ioo (max 0 (t - δ)) t ∈ 𝓝[<] t :=
        Ioo_mem_nhdsLT (max_lt ht.1 (by linarith))
      filter_upwards [hev] with τ ⟨hτ1, hτ2⟩
      have hτ0 : 0 ≤ τ := le_trans (le_max_left _ _) hτ1.le
      have hτδ : t - τ < δ := by linarith [le_max_right (0 : ℝ) (t - δ)]
      have hsub : (t - τ)⁻¹ * (∫ s in τ..t, heat (fun y => f y s) x (t - s)) - f x t =
          (t - τ)⁻¹ * ∫ s in τ..t, (heat (fun y => f y s) x (t - s) - f x t) := by
        rw [intervalIntegral.integral_sub
              ((intervalIntegrable_heat hP hT hcont hper hb ⟨ht.1.le, ht.2.le⟩).mono_set
                (Set.uIcc_subset_uIcc (by simp [hτ0, ht.1.le, hτ2.le]) (by simp [ht.1.le])))
              intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
        field_simp [(sub_pos.mpr hτ2).ne']
      rw [Real.dist_eq, hsub, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr hτ2)]
      have hint_diff : IntervalIntegrable (fun s => |heat (fun y => f y s) x (t - s) - f x t|) volume τ t :=
        (((intervalIntegrable_heat hP hT hcont hper hb ⟨ht.1.le, ht.2.le⟩).mono_set
          (Set.uIcc_subset_uIcc (by simp [hτ0, ht.1.le, hτ2.le]) (by simp [ht.1.le]))).sub
          intervalIntegrable_const).abs
      have hle : |∫ s in τ..t, (heat (fun y => f y s) x (t - s) - f x t)| ≤ (t - τ) * (ε / 2) := by
        calc |∫ s in τ..t, (heat (fun y => f y s) x (t - s) - f x t)|
            ≤ ∫ s in τ..t, |heat (fun y => f y s) x (t - s) - f x t| :=
              intervalIntegral.abs_integral_le_integral_abs hτ2.le
          _ ≤ ∫ s in τ..t, (ε / 2) := by
              refine intervalIntegral.integral_mono_on hτ2.le hint_diff intervalIntegrable_const (fun s ⟨hs1, hs2⟩ => ?_)
              have hdq : dist (s, t - s) (t, 0) < δ := by
                rw [Prod.dist_eq, max_lt_iff]
                exact ⟨by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith,
                       by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith⟩
              have hres := @hδf (s, t - s) ⟨⟨le_trans hτ0 hs1, le_trans hs2 ht.2.le⟩, sub_nonneg.mpr hs2⟩ hdq
              simpa [Real.dist_eq, heat] using hres.le
          _ = (t - τ) * (ε / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      calc (t - τ)⁻¹ * |∫ s in τ..t, (heat (fun y => f y s) x (t - s) - f x t)|
          ≤ (t - τ)⁻¹ * ((t - τ) * (ε / 2)) := by gcongr
        _ = ε / 2 := by field_simp [(sub_pos.mpr hτ2).ne']
        _ < ε := by linarith
    have h2 : Tendsto (fun τ => ∫ s in Ioc (0 : ℝ) t,
        if s < τ then (t - τ)⁻¹ * (heat (fun y => f y s) x (t - s) - heat (fun y => f y s) x (τ - s)) else 0)
        (𝓝[<] t) (𝓝 (duhamelX fx x t)) := by
      unfold duhamelX
      rw [intervalIntegral.integral_of_le ht.1.le]
      let bound : ℝ → ℝ := fun s => 2 * M' / Real.sqrt (Real.pi * (t - s))
      have hbound_int : IntegrableOn bound (Ioc 0 t) := by
        have h := (intervalIntegrable_inv_sqrt_sub ht.1.le).const_mul (2 * M')
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp h).congr (ae_of_all _ fun s => ?_)
        simp only [bound]; ring
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards [Ioo_mem_nhdsLT ht.1] with τ ⟨hτ0, hτt⟩
        have hmeas_set : MeasurableSet (Iio τ) := measurableSet_Iio
        have heq : (fun s => if s < τ then (t - τ)⁻¹ * (heat (fun y => f y s) x (t - s) - heat (fun y => f y s) x (τ - s)) else 0) =
            (Iio τ).indicator (fun s => (t - τ)⁻¹ * (heat (fun y => f y s) x (t - s) - heat (fun y => f y s) x (τ - s))) := by
          ext s; simp [Set.indicator]
        rw [heq]
        refine (aestronglyMeasurable_indicator_iff hmeas_set).mpr ?_
        have hsub : Ioc (0 : ℝ) t ∩ Iio τ ⊆ Ioc 0 τ := fun s ⟨⟨h0, _⟩, hlt⟩ => ⟨h0, hlt.le⟩
        -- Actually restrict to Ioc 0 t: on Ioc 0 t ∩ Iio τ it equals the continuous function
        have hc_on : ContinuousOn
            (fun s => (t - τ)⁻¹ * (heat (fun y => f y s) x (t - s) - heat (fun y => f y s) x (τ - s)))
            (Icc 0 τ) := by
          have hc1 : ContinuousOn (fun s => heat (fun y => f y s) x (t - s)) (Icc 0 τ) :=
            hch.comp (f := fun s : ℝ => (x, s, t - s)) (Continuous.continuousOn (by fun_prop))
              (fun s hs => ⟨trivial, ⟨hs.1, le_trans (le_trans hs.2 hτt.le) ht.2.le⟩, sub_nonneg.mpr (le_trans hs.2 hτt.le)⟩)
          have hc2 : ContinuousOn (fun s => heat (fun y => f y s) x (τ - s)) (Icc 0 τ) :=
            hch.comp (f := fun s : ℝ => (x, s, τ - s)) (Continuous.continuousOn (by fun_prop))
              (fun s hs => ⟨trivial, ⟨hs.1, le_trans (le_trans hs.2 hτt.le) ht.2.le⟩, sub_nonneg.mpr hs.2⟩)
          exact continuousOn_const.mul (hc1.sub hc2)
        exact ((hc_on.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mono_measure
          (by
            rw [Measure.restrict_restrict measurableSet_Iio]
            refine Measure.restrict_mono ?_ le_rfl
            intro s hs
            exact ⟨hs.2.1, hs.1⟩)
      · filter_upwards [Ioo_mem_nhdsLT ht.1] with τ ⟨hτ0, hτt⟩
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s ⟨hs0, hst⟩ => ?_)
        split_ifs with hsτ
        · have hs_in : s ∈ Ioo (0 : ℝ) T := ⟨hs0, lt_of_le_of_lt hst ht.2⟩
          rw [hftc s hs_in (τ - s) (t - s) (sub_pos.mpr hsτ) (by linarith)]
          rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr hτt)]
          have hc_int : IntervalIntegrable (fun r => |heatX (fun y => fx y s) x r|) volume (τ - s) (t - s) := by
            have hcr : ContinuousOn (fun r => |heatX (fun y => fx y s) x r|) (Icc (τ - s) (t - s)) :=
              (hchX.comp (f := fun r : ℝ => (x, s, r)) (Continuous.continuousOn (by fun_prop))
                (fun r hr => ⟨trivial, ⟨hs0.le, le_trans hst ht.2.le⟩, lt_of_lt_of_le (sub_pos.mpr hsτ) hr.1⟩)).abs
            exact hcr.intervalIntegrable_of_Icc (by linarith)
          have hinv_int : IntervalIntegrable (fun r => M' / Real.sqrt (Real.pi * r)) volume (τ - s) (t - s) := by
            have hcr : ContinuousOn (fun r => M' / Real.sqrt (Real.pi * r)) (Icc (τ - s) (t - s)) := by
              refine continuousOn_const.div ?_ (fun r hr => (Real.sqrt_pos.mpr (by nlinarith [Real.pi_pos, sub_pos.mpr hsτ, hr.1])).ne')
              fun_prop
            exact hcr.intervalIntegrable_of_Icc (by linarith)
          have hle1 : |∫ r in (τ - s)..(t - s), heatX (fun y => fx y s) x r| ≤
              ∫ r in (τ - s)..(t - s), M' / Real.sqrt (Real.pi * r) := by
            calc |∫ r in (τ - s)..(t - s), heatX (fun y => fx y s) x r|
                ≤ ∫ r in (τ - s)..(t - s), |heatX (fun y => fx y s) x r| :=
                  intervalIntegral.abs_integral_le_integral_abs (by linarith)
              _ ≤ ∫ r in (τ - s)..(t - s), M' / Real.sqrt (Real.pi * r) := by
                  refine intervalIntegral.integral_mono_on (by linarith) hc_int hinv_int (fun r hr => ?_)
                  have hfc' : Continuous (fun y => fx y s) :=
                    hcont'.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hs0.le, le_trans hst ht.2.le⟩)
                  exact heatX_bound (lt_of_lt_of_le (sub_pos.mpr hsτ) hr.1) hfc'
                    (fun y => hb' y s ⟨hs0.le, le_trans hst ht.2.le⟩) x
          have heval : ∫ r in (τ - s)..(t - s), M' / Real.sqrt (Real.pi * r) =
              (2 * M' / Real.sqrt Real.pi) * (Real.sqrt (t - s) - Real.sqrt (τ - s)) := by
            have hd_sq : ∀ r ∈ Set.uIcc (τ - s) (t - s),
                HasDerivAt (fun r => (2 * M' / Real.sqrt Real.pi) * Real.sqrt r)
                  (M' / Real.sqrt (Real.pi * r)) r := fun r hr => by
              rw [Set.uIcc_of_le (by linarith)] at hr
              have hrpos : 0 < r := lt_of_lt_of_le (sub_pos.mpr hsτ) hr.1
              have h1 := ((hasDerivAt_id r).sqrt hrpos.ne').const_mul (2 * M' / Real.sqrt Real.pi)
              refine hda_congr h1 (fun s => ?_) ?_
              · (try dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply, Function.comp_apply, id_eq]) <;> (first | ring | simp)
              (try dsimp only [id_eq])
              rw [Real.sqrt_mul Real.pi_pos.le]
              have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
              have hne2 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
              first | (field_simp [hne1, hne2]; ring) | field_simp [hne1, hne2] | ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sq hinv_int]; ring
          rw [heval] at hle1
          have hrat : (Real.sqrt (t - s) - Real.sqrt (τ - s)) / (t - τ) ≤ 1 / Real.sqrt (t - s) := by
            have hdiff_sq : (Real.sqrt (t - s) - Real.sqrt (τ - s)) * (Real.sqrt (t - s) + Real.sqrt (τ - s)) = t - τ := by
              have h1 : (Real.sqrt (t - s)) ^ 2 = t - s := Real.sq_sqrt (by linarith)
              have h2 : (Real.sqrt (τ - s)) ^ 2 = τ - s := Real.sq_sqrt (by linarith)
              nlinarith
            have hsum_pos : 0 < Real.sqrt (t - s) + Real.sqrt (τ - s) := by
              have : 0 < Real.sqrt (t - s) := Real.sqrt_pos.mpr (by linarith)
              have : 0 ≤ Real.sqrt (τ - s) := Real.sqrt_nonneg _
              linarith
            have heq_rat : (Real.sqrt (t - s) - Real.sqrt (τ - s)) / (t - τ) =
                1 / (Real.sqrt (t - s) + Real.sqrt (τ - s)) := by
              field_simp [(sub_pos.mpr hτt).ne', hsum_pos.ne']
              linarith
            rw [heq_rat]
            exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (by linarith [Real.sqrt_nonneg (τ - s)])
          calc (t - τ)⁻¹ * |∫ r in (τ - s)..(t - s), heatX (fun y => fx y s) x r|
              ≤ (t - τ)⁻¹ * ((2 * M' / Real.sqrt Real.pi) * (Real.sqrt (t - s) - Real.sqrt (τ - s))) := by gcongr
            _ = (2 * M' / Real.sqrt Real.pi) * ((Real.sqrt (t - s) - Real.sqrt (τ - s)) / (t - τ)) := by ring
            _ ≤ (2 * M' / Real.sqrt Real.pi) * (1 / Real.sqrt (t - s)) := by gcongr
            _ = bound s := by simp only [bound]; rw [Real.sqrt_mul Real.pi_pos.le]; ring
        · rw [norm_zero]; simp only [bound]; positivity
      · have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne] with s hst ⟨hs0, hsle⟩
        have hslt : s < t := lt_of_le_of_ne hsle hst
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0.le, le_trans hsle ht.2.le⟩
        have hfc : Continuous (fun y => f y s) :=
          hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        have hfc' : Continuous (fun y => fx y s) :=
          hcont'.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        have hderiv := (hasDerivAt_heat_t (sub_pos.mpr hslt) hfc (fun y => hb y s hsIcc)
          (fun y => hd y s hsIcc) hfc' (fun y => hb' y s hsIcc) x).comp t ((hasDerivAt_id t).sub_const s)
        simp only [mul_one] at hderiv
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsLT_le_nhdsNE t)
        refine hslope.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hslt] with τ ⟨hsτ, hτt⟩
        simp only [if_pos hsτ, slope_def_field]
        exact slope_flip _ _ _ _ hτt.ne
    refine (h1.add h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht.1] with τ ⟨hτ0, hτt⟩
    simp only [slope_def_field]
    unfold duhamel
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨ht.1.le, ht.2.le⟩).mono_set
        (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hτ0.le hτt.le)))
      ((intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨ht.1.le, ht.2.le⟩).mono_set
        (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hτ0.le hτt.le) Set.right_mem_uIcc))).symm
    have hrew_ind : ∫ s in Ioc (0 : ℝ) t,
        (if s < τ then (t - τ)⁻¹ * (heat (fun y => f y s) x (t - s) - heat (fun y => f y s) x (τ - s)) else 0) =
        (t - τ)⁻¹ * ((∫ s in (0 : ℝ)..τ, heat (fun y => f y s) x (t - s)) -
          (∫ s in (0 : ℝ)..τ, heat (fun y => f y s) x (τ - s))) := by
      have ha := (intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨ht.1.le, ht.2.le⟩).mono_set
        (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hτ0.le hτt.le))
      have hb1 := intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨hτ0.le, le_trans hτt.le ht.2.le⟩
      rw [← intervalIntegral.integral_sub ha hb1, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hτ0.le]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ τ := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hsτ
      by_cases h1 : s ∈ Ioc (0 : ℝ) t <;> by_cases h2 : s ∈ Ioc (0 : ℝ) τ
      · simp [Set.indicator, h1, h2, lt_of_le_of_ne h2.2 hsτ]
      · simp only [Set.indicator, if_pos h1, if_neg h2]
        have hnot : ¬ s < τ := fun hlt => h2 ⟨h1.1, hlt.le⟩
        simp [hnot]
      · exact absurd ⟨h2.1, le_trans h2.2 hτt.le⟩ h1
      · simp [Set.indicator, h1, h2]
    rw [hrew_ind, hsplit]
    have hne1 : τ - t ≠ 0 := (sub_neg.mpr hτt).ne
    have hinv : (t - τ)⁻¹ = -(τ - t)⁻¹ := by rw [← neg_sub τ t, neg_inv]
    rw [hinv]
    first | (rw [div_eq_inv_mul]; ring) | (field_simp; ring)
  · -- Right derivative: τ → t⁺
    have h1 : Tendsto (fun τ => (τ - t)⁻¹ * ∫ s in t..τ, heat (fun y => f y s) x (τ - s))
        (𝓝[>] t) (𝓝 (f x t)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hcw := (Metric.continuousWithinAt_iff.mp hcont_t0) (ε / 2) (by positivity)
      obtain ⟨δ, hδ, hδf⟩ := hcw
      have hev : Ioo t (min T (t + δ)) ∈ 𝓝[>] t :=
        Ioo_mem_nhdsGT (lt_min ht.2 (by linarith))
      filter_upwards [hev] with τ ⟨hτ1, hτ2⟩
      have hτT : τ ≤ T := le_trans hτ2.le (min_le_left _ _)
      have hτδ : τ - t < δ := by linarith [min_le_right T (t + δ)]
      have hint_τ : IntervalIntegrable (fun s => heat (fun y => f y s) x (τ - s)) volume t τ :=
        (intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨by linarith [ht.1], hτT⟩).mono_set
          (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht.1.le hτ1.le) (Set.mem_uIcc_of_le (by linarith [ht.1]) le_rfl))
      have hsub : (τ - t)⁻¹ * (∫ s in t..τ, heat (fun y => f y s) x (τ - s)) - f x t =
          (τ - t)⁻¹ * ∫ s in t..τ, (heat (fun y => f y s) x (τ - s) - f x t) := by
        rw [intervalIntegral.integral_sub hint_τ intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
        field_simp [(sub_pos.mpr hτ1).ne']
      rw [Real.dist_eq, hsub, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr hτ1)]
      have hle : |∫ s in t..τ, (heat (fun y => f y s) x (τ - s) - f x t)| ≤ (τ - t) * (ε / 2) := by
        calc |∫ s in t..τ, (heat (fun y => f y s) x (τ - s) - f x t)|
            ≤ ∫ s in t..τ, |heat (fun y => f y s) x (τ - s) - f x t| :=
              intervalIntegral.abs_integral_le_integral_abs hτ1.le
          _ ≤ ∫ s in t..τ, (ε / 2) := by
              refine intervalIntegral.integral_mono_on hτ1.le (hint_τ.sub intervalIntegrable_const).abs
                intervalIntegrable_const (fun s ⟨hs1, hs2⟩ => ?_)
              have hdq : dist (s, τ - s) (t, 0) < δ := by
                rw [Prod.dist_eq, max_lt_iff]
                exact ⟨by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith,
                       by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith⟩
              have hres := @hδf (s, τ - s) ⟨⟨le_trans ht.1.le hs1, le_trans hs2 hτT⟩, sub_nonneg.mpr hs2⟩ hdq
              simpa [Real.dist_eq, heat] using hres.le
          _ = (τ - t) * (ε / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      calc (τ - t)⁻¹ * |∫ s in t..τ, (heat (fun y => f y s) x (τ - s) - f x t)|
          ≤ (τ - t)⁻¹ * ((τ - t) * (ε / 2)) := by gcongr
        _ = ε / 2 := by field_simp [(sub_pos.mpr hτ1).ne']
        _ < ε := by linarith
    have h2 : Tendsto (fun τ => ∫ s in Ioc (0 : ℝ) t,
        (τ - t)⁻¹ * (heat (fun y => f y s) x (τ - s) - heat (fun y => f y s) x (t - s)))
        (𝓝[>] t) (𝓝 (duhamelX fx x t)) := by
      unfold duhamelX
      rw [intervalIntegral.integral_of_le ht.1.le]
      let bound : ℝ → ℝ := fun s => M' / Real.sqrt (Real.pi * (t - s))
      have hbound_int : IntegrableOn bound (Ioc 0 t) := by
        have h := (intervalIntegrable_inv_sqrt_sub ht.1.le).const_mul M'
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp h).congr (ae_of_all _ fun s => ?_)
        simp only [bound]; ring
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards [Ioo_mem_nhdsGT ht.2] with τ ⟨hτ1, hτ2⟩
        have ha := (intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨by linarith [ht.1], hτ2.le⟩).mono_set
          (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht.1.le hτ1.le))
        have hb1 := intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨ht.1.le, ht.2.le⟩
        exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp ha).sub
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hb1)).aestronglyMeasurable.const_mul _
      · filter_upwards [Ioo_mem_nhdsGT ht.2] with τ ⟨hτ1, hτ2⟩
        have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne] with s hst ⟨hs0, hsle⟩
        have hslt : s < t := lt_of_le_of_ne hsle hst
        have hs_in : s ∈ Ioo (0 : ℝ) T := ⟨hs0, lt_trans hslt ht.2⟩
        rw [hftc s hs_in (t - s) (τ - s) (sub_pos.mpr hslt) (by linarith)]
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr hτ1)]
        have hc_int : IntervalIntegrable (fun r => |heatX (fun y => fx y s) x r|) volume (t - s) (τ - s) := by
          have hcr : ContinuousOn (fun r => |heatX (fun y => fx y s) x r|) (Icc (t - s) (τ - s)) :=
            (hchX.comp (f := fun r : ℝ => (x, s, r)) (Continuous.continuousOn (by fun_prop))
              (fun r hr => ⟨trivial, ⟨hs0.le, le_trans hsle ht.2.le⟩, lt_of_lt_of_le (sub_pos.mpr hslt) hr.1⟩)).abs
          exact hcr.intervalIntegrable_of_Icc (by linarith)
        have hle1 : |∫ r in (t - s)..(τ - s), heatX (fun y => fx y s) x r| ≤
            (τ - t) * (M' / Real.sqrt (Real.pi * (t - s))) := by
          calc |∫ r in (t - s)..(τ - s), heatX (fun y => fx y s) x r|
              ≤ ∫ r in (t - s)..(τ - s), |heatX (fun y => fx y s) x r| :=
                intervalIntegral.abs_integral_le_integral_abs (by linarith)
            _ ≤ ∫ r in (t - s)..(τ - s), (M' / Real.sqrt (Real.pi * (t - s))) := by
                refine intervalIntegral.integral_mono_on (by linarith) hc_int intervalIntegrable_const (fun r hr => ?_)
                have hfc' : Continuous (fun y => fx y s) :=
                  hcont'.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hs0.le, le_trans hsle ht.2.le⟩)
                have hb1 := heatX_bound (lt_of_lt_of_le (sub_pos.mpr hslt) hr.1) hfc'
                  (fun y => hb' y s ⟨hs0.le, le_trans hsle ht.2.le⟩) x
                calc |heatX (fun y => fx y s) x r| ≤ M' / Real.sqrt (Real.pi * r) := hb1
                  _ ≤ M' / Real.sqrt (Real.pi * (t - s)) := by gcongr; exact hr.1
            _ = (τ - t) * (M' / Real.sqrt (Real.pi * (t - s))) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        calc (τ - t)⁻¹ * |∫ r in (t - s)..(τ - s), heatX (fun y => fx y s) x r|
            ≤ (τ - t)⁻¹ * ((τ - t) * (M' / Real.sqrt (Real.pi * (t - s)))) := by gcongr
          _ = bound s := by simp only [bound]; field_simp [(sub_pos.mpr hτ1).ne']
      · have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne] with s hst ⟨hs0, hsle⟩
        have hslt : s < t := lt_of_le_of_ne hsle hst
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0.le, le_trans hsle ht.2.le⟩
        have hfc : Continuous (fun y => f y s) :=
          hcont.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        have hfc' : Continuous (fun y => fx y s) :=
          hcont'.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        have hderiv := (hasDerivAt_heat_t (sub_pos.mpr hslt) hfc (fun y => hb y s hsIcc)
          (fun y => hd y s hsIcc) hfc' (fun y => hb' y s hsIcc) x).comp t ((hasDerivAt_id t).sub_const s)
        simp only [mul_one] at hderiv
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE t)
        refine hslope.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht.2] with τ ⟨hτ1, _⟩
        simp only [slope_def_field]
        exact div_eq_inv_mul _ _
    refine (h1.add h2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with τ ⟨hτ1, hτ2⟩
    simp only [slope_def_field]
    unfold duhamel
    have ha := (intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨by linarith [ht.1], hτ2.le⟩).mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le ht.1.le hτ1.le))
    have ha2 := (intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨by linarith [ht.1], hτ2.le⟩).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ht.1.le hτ1.le) (Set.mem_uIcc_of_le (by linarith [ht.1]) le_rfl))
    have hb1 := intervalIntegrable_heat (x := x) hP hT hcont hper hb ⟨ht.1.le, ht.2.le⟩
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals ha ha2).symm
    rw [← intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ha hb1, hsplit]
    field_simp [(sub_pos.mpr hτ1).ne']
    ring

-- Section 5: Picard iteration and convergence on [0, T]

structure PicardState where
  u : ℝ → ℝ → ℝ
  u1 : ℝ → ℝ → ℝ
  u2 : ℝ → ℝ → ℝ
  u3 : ℝ → ℝ → ℝ

noncomputable def picardStep (u₀ u₀1 u₀2 u₀3 g : ℝ → ℝ) (R : ℝ) (st : PicardState) : PicardState :=
  let f0 : ℝ → ℝ → ℝ := fun x s => g s * psi R (st.u1 x s)
  let f1 : ℝ → ℝ → ℝ := fun x s => g s * psi1 R (st.u1 x s) * st.u2 x s
  let f2 : ℝ → ℝ → ℝ := fun x s => g s * (psi2 R (st.u1 x s) * (st.u2 x s) ^ 2 + psi1 R (st.u1 x s) * st.u3 x s)
  { u := fun x t => heat u₀ x t + duhamel f0 x t
    u1 := fun x t => heat u₀1 x t + duhamelX f0 x t
    u2 := fun x t => heat u₀2 x t + duhamelX f1 x t
    u3 := fun x t => heat u₀3 x t + duhamelX f2 x t }

noncomputable def picardSeq (u₀ u₀1 u₀2 u₀3 g : ℝ → ℝ) (R : ℝ) : ℕ → PicardState
  | 0 => { u := fun x _ => u₀ x, u1 := fun x _ => u₀1 x, u2 := fun x _ => u₀2 x, u3 := fun x _ => u₀3 x }
  | n + 1 => picardStep u₀ u₀1 u₀2 u₀3 g R (picardSeq u₀ u₀1 u₀2 u₀3 g R n)

structure GoodState (P T : ℝ) (st : PicardState) : Prop where
  cont0 : ContinuousOn (fun p : ℝ × ℝ => st.u p.1 p.2) (univ ×ˢ Icc 0 T)
  cont1 : ContinuousOn (fun p : ℝ × ℝ => st.u1 p.1 p.2) (univ ×ˢ Icc 0 T)
  cont2 : ContinuousOn (fun p : ℝ × ℝ => st.u2 p.1 p.2) (univ ×ˢ Icc 0 T)
  cont3 : ContinuousOn (fun p : ℝ × ℝ => st.u3 p.1 p.2) (univ ×ˢ Icc 0 T)
  per0 : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => st.u x t) P
  per1 : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => st.u1 x t) P
  per2 : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => st.u2 x t) P
  per3 : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => st.u3 x t) P
  hd1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasDerivAt (fun y => st.u y t) (st.u1 x t) x
  hd2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasDerivAt (fun y => st.u1 y t) (st.u2 x t) x
  hd3 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasDerivAt (fun y => st.u2 y t) (st.u3 x t) x

lemma picardStep_good {P T R : ℝ} (hP : 0 < P) (hT : 0 ≤ T) (hR : 0 < R)
    {u₀ u₀1 u₀2 u₀3 g : ℝ → ℝ}
    (hu₀_c : Continuous u₀) (hu₀1_c : Continuous u₀1) (hu₀2_c : Continuous u₀2) (hu₀3_c : Continuous u₀3)
    (hu₀_p : Function.Periodic u₀ P) (hu₀1_p : Function.Periodic u₀1 P)
    (hu₀2_p : Function.Periodic u₀2 P) (hu₀3_p : Function.Periodic u₀3 P)
    (hu₀_d1 : ∀ x, HasDerivAt u₀ (u₀1 x) x) (hu₀_d2 : ∀ x, HasDerivAt u₀1 (u₀2 x) x)
    (hu₀_d3 : ∀ x, HasDerivAt u₀2 (u₀3 x) x)
    (hg_c : ContinuousOn g (Ici 0))
    {st : PicardState} (hst : GoodState P T st) :
    GoodState P T (picardStep u₀ u₀1 u₀2 u₀3 g R st) := by
  obtain ⟨M0, _, hM0⟩ := periodic_exists_bound hP hu₀_c hu₀_p
  obtain ⟨M1, _, hM1⟩ := periodic_exists_bound hP hu₀1_c hu₀1_p
  obtain ⟨M2, _, hM2⟩ := periodic_exists_bound hP hu₀2_c hu₀2_p
  obtain ⟨M3, _, hM3⟩ := periodic_exists_bound hP hu₀3_c hu₀3_p
  let f0 : ℝ → ℝ → ℝ := fun x s => g s * psi R (st.u1 x s)
  let f1 : ℝ → ℝ → ℝ := fun x s => g s * psi1 R (st.u1 x s) * st.u2 x s
  let f2 : ℝ → ℝ → ℝ := fun x s => g s * (psi2 R (st.u1 x s) * (st.u2 x s) ^ 2 + psi1 R (st.u1 x s) * st.u3 x s)
  have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
    hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
  have hpsi_c : Continuous (psi R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi hR z).continuousAt
  have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hR z).continuousAt
  have hpsi2_c : Continuous (psi2 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi2 hR z).continuousAt
  have hf0_c : ContinuousOn (fun p : ℝ × ℝ => f0 p.1 p.2) (univ ×ˢ Icc 0 T) :=
    hg_cT.mul (hpsi_c.comp_continuousOn hst.cont1)
  have hf1_c : ContinuousOn (fun p : ℝ × ℝ => f1 p.1 p.2) (univ ×ˢ Icc 0 T) :=
    (hg_cT.mul (hpsi1_c.comp_continuousOn hst.cont1)).mul hst.cont2
  have hf2_c : ContinuousOn (fun p : ℝ × ℝ => f2 p.1 p.2) (univ ×ˢ Icc 0 T) :=
    hg_cT.mul (((hpsi2_c.comp_continuousOn hst.cont1).mul (hst.cont2.pow 2)).add
      ((hpsi1_c.comp_continuousOn hst.cont1).mul hst.cont3))
  have hf0_p : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f0 x s) P := fun s hs x => by
    simp only [f0, hst.per1 s hs x]
  have hf1_p : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f1 x s) P := fun s hs x => by
    simp only [f1, hst.per1 s hs x, hst.per2 s hs x]
  have hf2_p : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f2 x s) P := fun s hs x => by
    simp only [f2, hst.per1 s hs x, hst.per2 s hs x, hst.per3 s hs x]
  obtain ⟨B0, _, hB0⟩ := periodic_param_exists_bound hP hT hf0_c hf0_p
  obtain ⟨B1, _, hB1⟩ := periodic_param_exists_bound hP hT hf1_c hf1_p
  obtain ⟨B2, _, hB2⟩ := periodic_param_exists_bound hP hT hf2_c hf2_p
  have hf0_d : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt (fun y => f0 y s) (f1 x s) x := fun x s hs => by
    have h1 := ((hasDerivAt_psi hR (st.u1 x s)).comp x (hst.hd2 s hs x)).const_mul (g s)
    exact h1.congr_deriv (by simp only [f1]; ring)
  have hf1_d : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt (fun y => f1 y s) (f2 x s) x := fun x s hs => by
    have h1 := (((hasDerivAt_psi1 hR (st.u1 x s)).comp x (hst.hd2 s hs x)).const_mul (g s)).mul (hst.hd3 s hs x)
    exact h1.congr_deriv (by simp only [f2, Function.comp_apply]; ring)
  have hsub : (univ : Set ℝ) ×ˢ Icc (0 : ℝ) T ⊆ (univ : Set ℝ) ×ˢ Ici 0 := Set.prod_mono Subset.rfl Icc_subset_Ici_self
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuousOn_heat_const hP hu₀_c hu₀_p hM0).mono hsub).add (continuousOn_duhamel hP hT hf0_c hf0_p hB0)
  · exact ((continuousOn_heat_const hP hu₀1_c hu₀1_p hM1).mono hsub).add (continuousOn_duhamelX hT hf0_c hB0)
  · exact ((continuousOn_heat_const hP hu₀2_c hu₀2_p hM2).mono hsub).add (continuousOn_duhamelX hT hf1_c hB1)
  · exact ((continuousOn_heat_const hP hu₀3_c hu₀3_p hM3).mono hsub).add (continuousOn_duhamelX hT hf2_c hB2)
  · intro t ht x
    have h1 := heat_periodic hu₀_p t x
    have h2 : duhamel f0 (x + P) t = duhamel f0 x t := by
      unfold duhamel; refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      exact heat_periodic (hf0_p s ⟨hs.1, le_trans hs.2 ht.2⟩) (t - s) x
    simp only [picardStep]; linarith
  · intro t ht x
    have h1 := heat_periodic hu₀1_p t x
    have h2 : duhamelX f0 (x + P) t = duhamelX f0 x t := by
      unfold duhamelX; refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      exact heatX_periodic (hf0_p s ⟨hs.1, le_trans hs.2 ht.2⟩) (t - s) x
    simp only [picardStep]; linarith
  · intro t ht x
    have h1 := heat_periodic hu₀2_p t x
    have h2 : duhamelX f1 (x + P) t = duhamelX f1 x t := by
      unfold duhamelX; refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      exact heatX_periodic (hf1_p s ⟨hs.1, le_trans hs.2 ht.2⟩) (t - s) x
    simp only [picardStep]; linarith
  · intro t ht x
    have h1 := heat_periodic hu₀3_p t x
    have h2 : duhamelX f2 (x + P) t = duhamelX f2 x t := by
      unfold duhamelX; refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      exact heatX_periodic (hf2_p s ⟨hs.1, le_trans hs.2 ht.2⟩) (t - s) x
    simp only [picardStep]; linarith
  · intro t ht x
    simp only [picardStep]
    have h1 : HasDerivAt (fun y => heat u₀ y t) (heat u₀1 x t) x := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simpa [heat] using hu₀_d1 x
      · exact hasDerivAt_heat_x_of_deriv htpos hu₀_c hM0 hu₀_d1 hu₀1_c hM1 x
    exact h1.add (hasDerivAt_duhamel_x hP hT hf0_c hf0_p hB0 ht x)
  · intro t ht x
    simp only [picardStep]
    have h1 : HasDerivAt (fun y => heat u₀1 y t) (heat u₀2 x t) x := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simpa [heat] using hu₀_d2 x
      · exact hasDerivAt_heat_x_of_deriv htpos hu₀1_c hM1 hu₀_d2 hu₀2_c hM2 x
    have h2 : (fun y => duhamelX f0 y t) = fun y => duhamel f1 y t :=
      funext fun y => duhamelX_eq_duhamel_deriv hT hf0_c hB0 hf0_d hf1_c hB1 ht y
    have h3 := h1.add (hasDerivAt_duhamel_x hP hT hf1_c hf1_p hB1 ht x)
    have h2y : ∀ y, duhamelX f0 y t = duhamel f1 y t := fun y => congrFun h2 y
    refine hda_congr h3 (fun y => ?_) rfl
    show heat u₀1 y t + duhamelX f0 y t = heat u₀1 y t + duhamel f1 y t
    rw [h2y]
  · intro t ht x
    simp only [picardStep]
    have h1 : HasDerivAt (fun y => heat u₀2 y t) (heat u₀3 x t) x := by
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simpa [heat] using hu₀_d3 x
      · exact hasDerivAt_heat_x_of_deriv htpos hu₀2_c hM2 hu₀_d3 hu₀3_c hM3 x
    have h2 : (fun y => duhamelX f1 y t) = fun y => duhamel f2 y t :=
      funext fun y => duhamelX_eq_duhamel_deriv hT hf1_c hB1 hf1_d hf2_c hB2 ht y
    have h3 := h1.add (hasDerivAt_duhamel_x hP hT hf2_c hf2_p hB2 ht x)
    have h2y : ∀ y, duhamelX f1 y t = duhamel f2 y t := fun y => congrFun h2 y
    refine hda_congr h3 (fun y => ?_) rfl
    show heat u₀2 y t + duhamelX f1 y t = heat u₀2 y t + duhamel f2 y t
    rw [h2y]

/-- Uniform limit of a sequence of functions with summable uniform differences on `S`. -/
lemma exists_tendstoUniformlyOn_of_summable {X : Type*} {S : Set X} {f : ℕ → X → ℝ} {b : ℕ → ℝ}
    (hb : Summable b)
    (hdiff : ∀ n, ∀ x ∈ S, |f (n + 1) x - f n x| ≤ b n) :
    ∃ F : X → ℝ, TendstoUniformlyOn f F atTop S := by
  have hcauchy : ∀ x ∈ S, CauchySeq (fun n => f n x) := fun x hx =>
    cauchySeq_of_summable_dist (hb.of_nonneg_of_le (fun _ => dist_nonneg) (fun n => by
      rw [Real.dist_eq, abs_sub_comm]; exact hdiff n x hx))
  have hex : ∀ x : X, ∃ y : ℝ, x ∈ S → Tendsto (fun n => f n x) atTop (𝓝 y) := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy x hx)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose F hF using hex
  refine ⟨F, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail : Tendsto (fun N => ∑' k, b (N + k)) atTop (𝓝 0) := by
    have h1 := hb.tendsto_atTop_zero
    have h2 : Tendsto (fun N => (∑' k, b k) - ∑ k ∈ Finset.range N, b k) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, b k)).sub hb.hasSum.tendsto_sum_nat
    refine h2.congr fun N => ?_
    have h3 := hb.sum_add_tsum_nat_add N
    have h4 : ∑' k, b (N + k) = ∑' i, b (i + N) := tsum_congr (fun k => by rw [add_comm])
    show (∑' k, b k) - ∑ k ∈ Finset.range N, b k = ∑' k, b (N + k)
    linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
  have hle_m : ∀ m, n ≤ m → |f m x - f n x| ≤ ∑ k ∈ Finset.range (m - n), b (n + k) := by
    intro m hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      calc |f (n + (d + 1)) x - f n x|
          = |(f (n + d + 1) x - f (n + d) x) + (f (n + d) x - f n x)| := by ring_nf
        _ ≤ |f (n + d + 1) x - f (n + d) x| + |f (n + d) x - f n x| := abs_add_le _ _
        _ ≤ b (n + d) + ∑ k ∈ Finset.range d, b (n + k) := add_le_add (hdiff (n + d) x hx) (ih (Nat.le_add_right n d))
        _ = (∑ k ∈ Finset.range d, b (n + k)) + b (n + d) := add_comm _ _
  have hle_tsum : ∀ m, n ≤ m → |f m x - f n x| ≤ ∑' k, b (n + k) := fun m hnm => by
    refine le_trans (hle_m m hnm) ?_
    have hbn : Summable (fun k => b (n + k)) := hb.comp_injective (add_right_injective n)
    have hnonneg : ∀ k, 0 ≤ b (n + k) := fun k => le_trans (abs_nonneg _) (hdiff (n + k) x hx)
    exact hbn.sum_le_tsum (Finset.range (m - n)) (fun k _ => hnonneg k)
  have hlim : |F x - f n x| ≤ ∑' k, b (n + k) := by
    have htend : Tendsto (fun m => |f m x - f n x|) atTop (𝓝 |F x - f n x|) :=
      ((hF x hx).sub tendsto_const_nhds).abs
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, hle_tsum⟩)
  have hsmall : ∑' k, b (n + k) < ε := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
    · exact h1
    · exact tsum_nonneg fun k => le_trans (abs_nonneg _) (hdiff (n + k) x hx)
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hlim hsmall

lemma summable_nat_pow_mul_half_pow (d : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) ^ d) * ((1 / 2 : ℝ) ^ n)) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ d) * (1 / 2 : ℝ) ^ n) := by
    have hr : (1 / 2 : ℝ) < 1 := by norm_num
    have hr0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    -- Compare n^d * (1/2)^n with C * (3/4)^n using tendsto_pow_const_div_const_pow_of_one_lt
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) ^ d) / ((3 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 3 / 2)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    have hgeom : Summable (fun n : ℕ => ((3 / 4 : ℝ) ^ n)) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine summable_of_isBigO_nat hgeom ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    have h2 : (n : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ n := (div_le_one (by positivity)).mp h1.le
    calc (n : ℝ) ^ d * (1 / 2 : ℝ) ^ n
        ≤ (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by gcongr
      _ = (3 / 4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  exact h

set_option maxHeartbeats 1600000 in
/-- Existence of a classical solution to the truncated Duhamel equation on `[0, T]`. -/
lemma exists_truncated_solution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {g : ℝ → ℝ} (hg_c : ContinuousOn g (Ici 0)) (hg_b : ∀ t, 0 ≤ t → 0 < g t ∧ g t < 1)
    {u₀ : ℝ → ℝ} (hu₀_s : ContDiff ℝ (⊤ : ℕ∞) u₀) (hu₀_p : Function.Periodic u₀ (2 * L))
    {R : ℝ} (hR : 0 < R) :
    ∃ st : PicardState,
      GoodState (2 * L) T st ∧
      (∀ x, st.u x 0 = u₀ x) ∧
      (∀ x, st.u1 x 0 = deriv u₀ x) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) T,
        st.u x t = heat u₀ x t + duhamel (fun y s => g s * psi R (st.u1 y s)) x t) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) T,
        st.u1 x t = heat (deriv u₀) x t + duhamelX (fun y s => g s * psi R (st.u1 y s)) x t) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) T,
        st.u1 x t = heat (deriv u₀) x t + duhamel (fun y s => g s * psi1 R (st.u1 y s) * st.u2 y s) x t) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) T,
        st.u2 x t = heat (deriv (deriv u₀)) x t + duhamelX (fun y s => g s * psi1 R (st.u1 y s) * st.u2 y s) x t) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) T,
        st.u3 x t = heat (deriv (deriv (deriv u₀))) x t +
          duhamelX (fun y s => g s * (psi2 R (st.u1 y s) * (st.u2 y s) ^ 2 + psi1 R (st.u1 y s) * st.u3 y s)) x t) := by
  have hP : 0 < 2 * L := by linarith
  let u₀1 := deriv u₀
  let u₀2 := deriv u₀1
  let u₀3 := deriv u₀2
  have hu₀_c : Continuous u₀ := hu₀_s.continuous
  have hu₀1_s : ContDiff ℝ (⊤ : ℕ∞) u₀1 := hu₀_s.deriv'
  have hu₀2_s : ContDiff ℝ (⊤ : ℕ∞) u₀2 := hu₀1_s.deriv'
  have hu₀3_s : ContDiff ℝ (⊤ : ℕ∞) u₀3 := hu₀2_s.deriv'
  have hu₀1_c : Continuous u₀1 := hu₀1_s.continuous
  have hu₀2_c : Continuous u₀2 := hu₀2_s.continuous
  have hu₀3_c : Continuous u₀3 := hu₀3_s.continuous
  have hu₀1_p : Function.Periodic u₀1 (2 * L) := periodic_deriv hu₀_p
  have hu₀2_p : Function.Periodic u₀2 (2 * L) := periodic_deriv hu₀1_p
  have hu₀3_p : Function.Periodic u₀3 (2 * L) := periodic_deriv hu₀2_p
  have hu₀_d1 : ∀ x, HasDerivAt u₀ (u₀1 x) x := fun x => (hu₀_s.differentiable (by simp) x).hasDerivAt
  have hu₀_d2 : ∀ x, HasDerivAt u₀1 (u₀2 x) x := fun x => (hu₀1_s.differentiable (by simp) x).hasDerivAt
  have hu₀_d3 : ∀ x, HasDerivAt u₀2 (u₀3 x) x := fun x => (hu₀2_s.differentiable (by simp) x).hasDerivAt
  obtain ⟨M0, hM0_0, hM0⟩ := periodic_exists_bound hP hu₀_c hu₀_p
  obtain ⟨M1, hM1_0, hM1⟩ := periodic_exists_bound hP hu₀1_c hu₀1_p
  obtain ⟨M2, hM2_0, hM2⟩ := periodic_exists_bound hP hu₀2_c hu₀2_p
  obtain ⟨M3, hM3_0, hM3⟩ := periodic_exists_bound hP hu₀3_c hu₀3_p
  obtain ⟨C, hC_pos, hpsi0, hpsi1, hpsi2, hpsi3⟩ := psi_bounds hR
  let seq := picardSeq u₀ u₀1 u₀2 u₀3 g R
  have hgood : ∀ n, GoodState (2 * L) T (seq n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨(hu₀_c.comp continuous_fst).continuousOn, (hu₀1_c.comp continuous_fst).continuousOn,
             (hu₀2_c.comp continuous_fst).continuousOn, (hu₀3_c.comp continuous_fst).continuousOn,
             fun _ _ => hu₀_p, fun _ _ => hu₀1_p, fun _ _ => hu₀2_p, fun _ _ => hu₀3_p,
             fun _ _ => hu₀_d1, fun _ _ => hu₀_d2, fun _ _ => hu₀_d3⟩
    | succ n ih =>
      exact picardStep_good hP hT.le hR hu₀_c hu₀1_c hu₀2_c hu₀3_c hu₀_p hu₀1_p hu₀2_p hu₀3_p
        hu₀_d1 hu₀_d2 hu₀_d3 hg_c ih
  have hg_abs : ∀ s ∈ Icc (0 : ℝ) T, |g s| ≤ 1 := fun s hs => by
    have ⟨h1, h2⟩ := hg_b s hs.1
    rw [abs_of_pos h1]; exact h2.le
  -- Choose exponential weight lam such that 3 * C / sqrt lam ≤ 1 / 2
  let lam : ℝ := (6 * C) ^ 2 + 1
  have hlam : 0 < lam := by positivity
  have hcontr : 3 * C / Real.sqrt lam ≤ 1 / 2 := by
    have hsq : 6 * C ≤ Real.sqrt lam := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * C)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    rw [div_le_iff₀ hsq_pos]; linarith
  -- Helper: bound on |duhamelX (f - h) x t| when |f y s - h y s| ≤ A * exp (lam * s)
  have hduhamelX_le : ∀ (f : ℝ → ℝ → ℝ) (A : ℝ), 0 ≤ A →
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T) →
      (∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ A * Real.exp (lam * s)) →
      ∀ x, ∀ t ∈ Icc (0 : ℝ) T, |duhamelX f x t| ≤ A * (3 / Real.sqrt lam) * Real.exp (lam * t) := by
    intro f A hA hfc hfb x t ht
    have hfbM : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ A * Real.exp (lam * T) := fun y s hs => by
      calc |f y s| ≤ A * Real.exp (lam * s) := hfb y s hs
        _ ≤ A * Real.exp (lam * T) := by gcongr; exact hs.2
    have hint_f := intervalIntegrable_heatX hT.le hfc hfbM ht (x := x)
    have hint_rhs : IntervalIntegrable (fun s => A * ((1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s))) volume 0 t :=
      ((intervalIntegrable_inv_sqrt_sub ht.1).mul_continuousOn (by fun_prop)).const_mul A
    unfold duhamelX
    calc |∫ s in (0 : ℝ)..t, heatX (fun y => f y s) x (t - s)|
        ≤ ∫ s in (0 : ℝ)..t, |heatX (fun y => f y s) x (t - s)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, A * ((1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s)) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1 hint_f.abs hint_rhs ?_
          have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hne] with s hst ⟨hs0, hsle⟩
          have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hsle hst)
          have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0, le_trans hsle ht.2⟩
          have hfcs : Continuous (fun y => f y s) :=
            hfc.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
          have hb1 := heatX_bound hts hfcs (fun y => hfb y s hsIcc) x
          linarith [show A * Real.exp (lam * s) / Real.sqrt (Real.pi * (t - s)) =
              A * ((1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s)) by ring]
      _ = A * ∫ s in (0 : ℝ)..t, (1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ A * ((3 / Real.sqrt lam) * Real.exp (lam * t)) := by
          gcongr; exact intervalIntegral_inv_sqrt_exp_le hlam ht.1
      _ = A * (3 / Real.sqrt lam) * Real.exp (lam * t) := by ring
  -- Helper: bound on |duhamel f x t| when |f y s| ≤ A * exp (lam * s)
  have hduhamel_le : ∀ (f : ℝ → ℝ → ℝ) (A : ℝ), 0 ≤ A →
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc 0 T) →
      (∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => f x s) (2 * L)) →
      (∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ A * Real.exp (lam * s)) →
      ∀ x, ∀ t ∈ Icc (0 : ℝ) T, |duhamel f x t| ≤ A * (1 / lam) * Real.exp (lam * t) := by
    intro f A hA hfc hfp hfb x t ht
    have hfbM : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ A * Real.exp (lam * T) := fun y s hs => by
      calc |f y s| ≤ A * Real.exp (lam * s) := hfb y s hs
        _ ≤ A * Real.exp (lam * T) := by gcongr; exact hs.2
    have hint_f := intervalIntegrable_heat hP hT.le hfc hfp hfbM ht (x := x)
    have hint_rhs : IntervalIntegrable (fun s => A * Real.exp (lam * s)) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    unfold duhamel
    calc |∫ s in (0 : ℝ)..t, heat (fun y => f y s) x (t - s)|
        ≤ ∫ s in (0 : ℝ)..t, |heat (fun y => f y s) x (t - s)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, A * Real.exp (lam * s) := by
          refine intervalIntegral.integral_mono_on ht.1 hint_f.abs hint_rhs (fun s ⟨hs0, hsle⟩ => ?_)
          have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0, le_trans hsle ht.2⟩
          have hfcs : Continuous (fun y => f y s) :=
            hfc.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
          exact heat_bound hfcs (fun y => hfb y s hsIcc) x
      _ = A * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) := intervalIntegral.integral_const_mul _ _
      _ ≤ A * ((1 / lam) * Real.exp (lam * t)) := by gcongr; exact intervalIntegral_exp_le hlam ht.1
      _ = A * (1 / lam) * Real.exp (lam * t) := by ring
  -- Step 1: Convergence of u1 (and u)
  have hpsi_lip : ∀ a b, |psi R a - psi R b| ≤ C * |a - b| :=
    lipschitz_of_hasDerivAt_bound hC_pos.le (hasDerivAt_psi hR) hpsi1
  have hpsi1_lip : ∀ a b, |psi1 R a - psi1 R b| ≤ C * |a - b| :=
    lipschitz_of_hasDerivAt_bound hC_pos.le (hasDerivAt_psi1 hR) hpsi2
  have hpsi2_lip : ∀ a b, |psi2 R a - psi2 R b| ≤ C * |a - b| :=
    lipschitz_of_hasDerivAt_bound hC_pos.le (hasDerivAt_psi2 hR) hpsi3
  -- Bound on |seq 1 .u1 - seq 0 .u1|
  obtain ⟨D1, hD1_0, hD1⟩ : ∃ D1 : ℝ, 0 ≤ D1 ∧ ∀ x, ∀ t ∈ Icc (0 : ℝ) T,
      |(seq 1).u1 x t - (seq 0).u1 x t| ≤ D1 * Real.exp (lam * t) := by
    have hcd : ContinuousOn (fun p : ℝ × ℝ => (seq 1).u1 p.1 p.2 - (seq 0).u1 p.1 p.2) (univ ×ˢ Icc 0 T) :=
      (hgood 1).cont1.sub (hgood 0).cont1
    have hpd : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => (seq 1).u1 x t - (seq 0).u1 x t) (2 * L) :=
      fun t ht => periodic_comp2 ((hgood 1).per1 t ht) ((hgood 0).per1 t ht) (fun a b => a - b)
    obtain ⟨B, hB0, hB⟩ := periodic_param_exists_bound hP hT.le hcd hpd
    refine ⟨B, hB0, fun x t ht => ?_⟩
    have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (by nlinarith [ht.1])
    calc |(seq 1).u1 x t - (seq 0).u1 x t| ≤ B := hB x t ht
      _ = B * 1 := (mul_one _).symm
      _ ≤ B * Real.exp (lam * t) := by gcongr
  have hu1_diff : ∀ n x, ∀ t ∈ Icc (0 : ℝ) T,
      |(seq (n + 1)).u1 x t - (seq n).u1 x t| ≤ D1 * ((1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by
    intro n
    induction n with
    | zero => simpa using hD1
    | succ n ih =>
      intro x t ht
      let diff_f : ℝ → ℝ → ℝ := fun y s =>
        g s * psi R ((seq (n + 1)).u1 y s) - g s * psi R ((seq n).u1 y s)
      have hdiff_eq : (seq (n + 2)).u1 x t - (seq (n + 1)).u1 x t = duhamelX diff_f x t := by
        simp only [seq, picardSeq, picardStep]
        have h1 : heat u₀1 x t + duhamelX (fun y s => g s * psi R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s)) x t -
            (heat u₀1 x t + duhamelX (fun y s => g s * psi R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s)) x t) =
            duhamelX (fun y s => g s * psi R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s)) x t -
            duhamelX (fun y s => g s * psi R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s)) x t := by ring
        refine h1.trans ?_
        unfold duhamelX
        have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
          hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
        have hpsi_c : Continuous (psi R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi hR z).continuousAt
        have hfa : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi R ((seq (n + 1)).u1 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
          hg_cT.mul (hpsi_c.comp_continuousOn (hgood (n + 1)).cont1)
        have hfb : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi R ((seq n).u1 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
          hg_cT.mul (hpsi_c.comp_continuousOn (hgood n).cont1)
        have hba : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi R ((seq (n + 1)).u1 y s)| ≤ C := fun y s hs => by
          rw [abs_mul]; calc |g s| * |psi R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi0 _) (abs_nonneg _) zero_le_one
            _ = C := one_mul _
        have hbb : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi R ((seq n).u1 y s)| ≤ C := fun y s hs => by
          rw [abs_mul]; calc |g s| * |psi R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi0 _) (abs_nonneg _) zero_le_one
            _ = C := one_mul _
        rw [← intervalIntegral.integral_sub
          (intervalIntegrable_heatX hT.le hfa hba ht) (intervalIntegrable_heatX hT.le hfb hbb ht)]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with s hst hs
        rw [Set.uIoc_of_le ht.1] at hs
        have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
        unfold heatX; rw [if_pos hts, if_pos hts, if_pos hts]
        have hf1c : Continuous (fun y => g s * psi R ((seq (n + 1)).u1 y s)) :=
          hfa.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        have hf2c : Continuous (fun y => g s * psi R ((seq n).u1 y s)) :=
          hfb.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        rw [← integral_sub (integrable_Kx_mul hts hf1c (fun y => hba y s hsIcc) x)
          (integrable_Kx_mul hts hf2c (fun y => hbb y s hsIcc) x)]
        congr 1; ext y; simp only [diff_f]; ring
      rw [hdiff_eq]
      have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
        hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
      have hpsi_c : Continuous (psi R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi hR z).continuousAt
      have hdfc : ContinuousOn (fun p : ℝ × ℝ => diff_f p.1 p.2) (univ ×ˢ Icc 0 T) :=
        (hg_cT.mul (hpsi_c.comp_continuousOn (hgood (n + 1)).cont1)).sub
          (hg_cT.mul (hpsi_c.comp_continuousOn (hgood n).cont1))
      have hdf_b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T,
          |diff_f y s| ≤ (C * (D1 * (1 / 2 : ℝ) ^ n)) * Real.exp (lam * s) := fun y s hs => by
        simp only [diff_f]
        rw [← mul_sub, abs_mul]
        calc |g s| * |psi R ((seq (n + 1)).u1 y s) - psi R ((seq n).u1 y s)|
            ≤ 1 * (C * |(seq (n + 1)).u1 y s - (seq n).u1 y s|) :=
              mul_le_mul (hg_abs s hs) (hpsi_lip _ _) (abs_nonneg _) zero_le_one
          _ = C * |(seq (n + 1)).u1 y s - (seq n).u1 y s| := one_mul _
          _ ≤ C * (D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by gcongr; exact ih y s hs
          _ = (C * (D1 * (1 / 2 : ℝ) ^ n)) * Real.exp (lam * s) := by ring
      have hres := hduhamelX_le diff_f (C * (D1 * (1 / 2 : ℝ) ^ n)) (by positivity) hdfc hdf_b x t ht
      calc |duhamelX diff_f x t|
          ≤ C * (D1 * (1 / 2 : ℝ) ^ n) * (3 / Real.sqrt lam) * Real.exp (lam * t) := hres
        _ = (3 * C / Real.sqrt lam) * (D1 * (1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by ring
        _ ≤ (1 / 2 : ℝ) * (D1 * (1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by gcongr
        _ = D1 * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam * t) := by rw [pow_succ]; ring
  -- Bound on |seq (n+1).u - seq n.u|
  have hu0_diff : ∀ n x, ∀ t ∈ Icc (0 : ℝ) T,
      |(seq (n + 2)).u x t - (seq (n + 1)).u x t| ≤ (C * D1 / lam) * ((1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by
    intro n x t ht
    let diff_f : ℝ → ℝ → ℝ := fun y s =>
      g s * psi R ((seq (n + 1)).u1 y s) - g s * psi R ((seq n).u1 y s)
    have hdiff_eq : (seq (n + 2)).u x t - (seq (n + 1)).u x t = duhamel diff_f x t := by
      simp only [seq, picardSeq, picardStep]
      have h1 : heat u₀ x t + duhamel (fun y s => g s * psi R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s)) x t -
          (heat u₀ x t + duhamel (fun y s => g s * psi R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s)) x t) =
          duhamel (fun y s => g s * psi R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s)) x t -
          duhamel (fun y s => g s * psi R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s)) x t := by ring
      refine h1.trans ?_
      unfold duhamel
      have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
        hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
      have hpsi_c : Continuous (psi R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi hR z).continuousAt
      have hfa : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi R ((seq (n + 1)).u1 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
        hg_cT.mul (hpsi_c.comp_continuousOn (hgood (n + 1)).cont1)
      have hfb : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi R ((seq n).u1 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
        hg_cT.mul (hpsi_c.comp_continuousOn (hgood n).cont1)
      have hpa : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => g s * psi R ((seq (n + 1)).u1 y s)) (2 * L) :=
        fun s hs => periodic_comp ((hgood (n + 1)).per1 s hs) (fun z => g s * psi R z)
      have hpb : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => g s * psi R ((seq n).u1 y s)) (2 * L) :=
        fun s hs => periodic_comp ((hgood n).per1 s hs) (fun z => g s * psi R z)
      have hba : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi R ((seq (n + 1)).u1 y s)| ≤ C := fun y s hs => by
        rw [abs_mul]; calc |g s| * |psi R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi0 _) (abs_nonneg _) zero_le_one
          _ = C := one_mul _
      have hbb : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi R ((seq n).u1 y s)| ≤ C := fun y s hs => by
        rw [abs_mul]; calc |g s| * |psi R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi0 _) (abs_nonneg _) zero_le_one
          _ = C := one_mul _
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_heat hP hT.le hfa hpa hba ht) (intervalIntegrable_heat hP hT.le hfb hpb hbb ht)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hst hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
      unfold heat; rw [if_pos hts, if_pos hts, if_pos hts]
      have hf1c : Continuous (fun y => g s * psi R ((seq (n + 1)).u1 y s)) :=
        hfa.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
      have hf2c : Continuous (fun y => g s * psi R ((seq n).u1 y s)) :=
        hfb.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
      rw [← integral_sub (integrable_K_mul hts hf1c (fun y => hba y s hsIcc) x)
        (integrable_K_mul hts hf2c (fun y => hbb y s hsIcc) x)]
      congr 1; ext y; simp only [diff_f]; ring
    rw [hdiff_eq]
    have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
      hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
    have hpsi_c : Continuous (psi R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi hR z).continuousAt
    have hdfc : ContinuousOn (fun p : ℝ × ℝ => diff_f p.1 p.2) (univ ×ˢ Icc 0 T) :=
      (hg_cT.mul (hpsi_c.comp_continuousOn (hgood (n + 1)).cont1)).sub
        (hg_cT.mul (hpsi_c.comp_continuousOn (hgood n).cont1))
    have hdfp : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => diff_f y s) (2 * L) := fun s hs y => by
      simp only [diff_f, (hgood (n + 1)).per1 s hs y, (hgood n).per1 s hs y]
    have hdf_b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T,
        |diff_f y s| ≤ (C * (D1 * (1 / 2 : ℝ) ^ n)) * Real.exp (lam * s) := fun y s hs => by
      simp only [diff_f]; rw [← mul_sub, abs_mul]
      calc |g s| * |psi R ((seq (n + 1)).u1 y s) - psi R ((seq n).u1 y s)|
          ≤ 1 * (C * |(seq (n + 1)).u1 y s - (seq n).u1 y s|) :=
            mul_le_mul (hg_abs s hs) (hpsi_lip _ _) (abs_nonneg _) zero_le_one
        _ = C * |(seq (n + 1)).u1 y s - (seq n).u1 y s| := one_mul _
        _ ≤ C * (D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by gcongr; exact hu1_diff n y s hs
        _ = (C * (D1 * (1 / 2 : ℝ) ^ n)) * Real.exp (lam * s) := by ring
    have hres := hduhamel_le diff_f (C * (D1 * (1 / 2 : ℝ) ^ n)) (by positivity) hdfc hdfp hdf_b x t ht
    linarith [show C * (D1 * (1 / 2 : ℝ) ^ n) * (1 / lam) * Real.exp (lam * t) =
        C * D1 / lam * (1 / 2 : ℝ) ^ n * Real.exp (lam * t) by ring]
  -- Step 2: Uniform bound and convergence of u2
  have hu2_bound : ∀ n x, ∀ t ∈ Icc (0 : ℝ) T,
      |(seq n).u2 x t| ≤ 2 * M2 * Real.exp (lam * t) := by
    intro n
    induction n with
    | zero =>
      intro x t ht
      have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (by nlinarith [ht.1])
      simp only [seq, picardSeq]
      calc |u₀2 x| ≤ M2 := hM2 x
        _ ≤ 2 * M2 * 1 := by linarith
        _ ≤ 2 * M2 * Real.exp (lam * t) := by gcongr
    | succ n ih =>
      intro x t ht
      simp only [seq, picardSeq, picardStep]
      let f1 : ℝ → ℝ → ℝ := fun y s => g s * psi1 R ((seq n).u1 y s) * (seq n).u2 y s
      have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
        hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
      have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hR z).continuousAt
      have hf1c : ContinuousOn (fun p : ℝ × ℝ => f1 p.1 p.2) (univ ×ˢ Icc 0 T) :=
        (hg_cT.mul (hpsi1_c.comp_continuousOn (hgood n).cont1)).mul (hgood n).cont2
      have hf1b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |f1 y s| ≤ (C * (2 * M2)) * Real.exp (lam * s) := fun y s hs => by
        simp only [f1]; rw [abs_mul, abs_mul]
        calc |g s| * |psi1 R ((seq n).u1 y s)| * |(seq n).u2 y s|
            ≤ 1 * C * (2 * M2 * Real.exp (lam * s)) := by
              have h1 : |g s| * |psi1 R ((seq n).u1 y s)| ≤ 1 * C :=
                mul_le_mul (hg_abs s hs) (hpsi1 _) (abs_nonneg _) zero_le_one
              exact mul_le_mul h1 (ih y s hs) (abs_nonneg _) (by positivity)
          _ = (C * (2 * M2)) * Real.exp (lam * s) := by ring
      have hres := hduhamelX_le f1 (C * (2 * M2)) (by positivity) hf1c hf1b x t ht
      have hh : |heat u₀2 x t| ≤ M2 := heat_bound hu₀2_c hM2 x
      have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (by nlinarith [ht.1])
      calc |heat u₀2 x t + duhamelX f1 x t|
          ≤ |heat u₀2 x t| + |duhamelX f1 x t| := abs_add_le _ _
        _ ≤ M2 * Real.exp (lam * t) + C * (2 * M2) * (3 / Real.sqrt lam) * Real.exp (lam * t) := by
            have : M2 ≤ M2 * Real.exp (lam * t) := by nlinarith
            linarith
        _ = M2 * Real.exp (lam * t) + (3 * C / Real.sqrt lam) * (2 * M2) * Real.exp (lam * t) := by ring
        _ ≤ M2 * Real.exp (lam * t) + (1 / 2 : ℝ) * (2 * M2) * Real.exp (lam * t) := by gcongr
        _ = 2 * M2 * Real.exp (lam * t) := by ring
  let B2 : ℝ := 2 * M2 * Real.exp (lam * T)
  have hB2_0 : 0 ≤ B2 := by positivity
  have hu2_unif : ∀ n x, ∀ t ∈ Icc (0 : ℝ) T, |(seq n).u2 x t| ≤ B2 := fun n x t ht => by
    calc |(seq n).u2 x t| ≤ 2 * M2 * Real.exp (lam * t) := hu2_bound n x t ht
      _ ≤ 2 * M2 * Real.exp (lam * T) := by gcongr; exact ht.2
  -- Convergence of u2
  obtain ⟨D2, hD2_0, hD2⟩ : ∃ D2 : ℝ, 0 ≤ D2 ∧ ∀ x, ∀ t ∈ Icc (0 : ℝ) T,
      |(seq 1).u2 x t - (seq 0).u2 x t| ≤ D2 * Real.exp (lam * t) := by
    refine ⟨2 * B2, by positivity, fun x t ht => ?_⟩
    have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (by nlinarith [ht.1])
    calc |(seq 1).u2 x t - (seq 0).u2 x t|
        ≤ |(seq 1).u2 x t| + |(seq 0).u2 x t| := abs_sub _ _
      _ ≤ B2 + B2 := add_le_add (hu2_unif 1 x t ht) (hu2_unif 0 x t ht)
      _ = 2 * B2 * 1 := by ring
      _ ≤ 2 * B2 * Real.exp (lam * t) := by gcongr
  let K2 : ℝ := B2 * D1
  have hK2_0 : 0 ≤ K2 := by positivity
  have hu2_diff : ∀ n x, ∀ t ∈ Icc (0 : ℝ) T,
      |(seq (n + 1)).u2 x t - (seq n).u2 x t| ≤ (D2 + (n : ℝ) * K2) * ((1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by
    intro n
    induction n with
    | zero => simpa using hD2
    | succ n ih =>
      intro x t ht
      let diff_f : ℝ → ℝ → ℝ := fun y s =>
        g s * psi1 R ((seq (n + 1)).u1 y s) * (seq (n + 1)).u2 y s -
          g s * psi1 R ((seq n).u1 y s) * (seq n).u2 y s
      have hdiff_eq : (seq (n + 2)).u2 x t - (seq (n + 1)).u2 x t = duhamelX diff_f x t := by
        simp only [seq, picardSeq, picardStep]
        have h1 : heat u₀2 x t + duhamelX (fun y s => g s * psi1 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s) *
              (picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u2 y s) x t -
            (heat u₀2 x t + duhamelX (fun y s => g s * psi1 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s) *
              (picardSeq u₀ u₀1 u₀2 u₀3 g R n).u2 y s) x t) =
            duhamelX (fun y s => g s * psi1 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s) *
              (picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u2 y s) x t -
            duhamelX (fun y s => g s * psi1 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s) *
              (picardSeq u₀ u₀1 u₀2 u₀3 g R n).u2 y s) x t := by ring
        refine h1.trans ?_
        unfold duhamelX
        have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
          hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
        have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hR z).continuousAt
        have hfa : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi1 R ((seq (n + 1)).u1 p.1 p.2) * (seq (n + 1)).u2 p.1 p.2) (univ ×ˢ Icc 0 T) :=
          (hg_cT.mul (hpsi1_c.comp_continuousOn (hgood (n + 1)).cont1)).mul (hgood (n + 1)).cont2
        have hfb : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi1 R ((seq n).u1 p.1 p.2) * (seq n).u2 p.1 p.2) (univ ×ˢ Icc 0 T) :=
          (hg_cT.mul (hpsi1_c.comp_continuousOn (hgood n).cont1)).mul (hgood n).cont2
        have hba : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi1 R ((seq (n + 1)).u1 y s) * (seq (n + 1)).u2 y s| ≤ C * B2 := fun y s hs => by
          rw [abs_mul, abs_mul]
          have h1 : |g s| * |psi1 R ((seq (n + 1)).u1 y s)| ≤ C := by
            calc |g s| * |psi1 R ((seq (n + 1)).u1 y s)| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi1 _) (abs_nonneg _) zero_le_one
              _ = C := one_mul _
          exact mul_le_mul h1 (hu2_unif (n + 1) y s hs) (abs_nonneg _) hC_pos.le
        have hbb : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi1 R ((seq n).u1 y s) * (seq n).u2 y s| ≤ C * B2 := fun y s hs => by
          rw [abs_mul, abs_mul]
          have h1 : |g s| * |psi1 R ((seq n).u1 y s)| ≤ C := by
            calc |g s| * |psi1 R ((seq n).u1 y s)| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi1 _) (abs_nonneg _) zero_le_one
              _ = C := one_mul _
          exact mul_le_mul h1 (hu2_unif n y s hs) (abs_nonneg _) hC_pos.le
        rw [← intervalIntegral.integral_sub
          (intervalIntegrable_heatX hT.le hfa hba ht) (intervalIntegrable_heatX hT.le hfb hbb ht)]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with s hst hs
        rw [Set.uIoc_of_le ht.1] at hs
        have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
        unfold heatX; rw [if_pos hts, if_pos hts, if_pos hts]
        have hf1c : Continuous (fun y => g s * psi1 R ((seq (n + 1)).u1 y s) * (seq (n + 1)).u2 y s) :=
          hfa.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        have hf2c : Continuous (fun y => g s * psi1 R ((seq n).u1 y s) * (seq n).u2 y s) :=
          hfb.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        rw [← integral_sub (integrable_Kx_mul hts hf1c (fun y => hba y s hsIcc) x)
          (integrable_Kx_mul hts hf2c (fun y => hbb y s hsIcc) x)]
        congr 1; ext y; simp only [diff_f]; ring
      rw [hdiff_eq]
      have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
        hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
      have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hR z).continuousAt
      have hdfc : ContinuousOn (fun p : ℝ × ℝ => diff_f p.1 p.2) (univ ×ˢ Icc 0 T) :=
        ((hg_cT.mul (hpsi1_c.comp_continuousOn (hgood (n + 1)).cont1)).mul (hgood (n + 1)).cont2).sub
          ((hg_cT.mul (hpsi1_c.comp_continuousOn (hgood n).cont1)).mul (hgood n).cont2)
      let A := C * ((D2 + (n : ℝ) * K2) + K2) * ((1 / 2 : ℝ) ^ n)
      have hA : 0 ≤ A := by positivity
      have hdf_b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |diff_f y s| ≤ A * Real.exp (lam * s) := fun y s hs => by
        simp only [diff_f]
        have hdecomp : g s * psi1 R ((seq (n + 1)).u1 y s) * (seq (n + 1)).u2 y s -
            g s * psi1 R ((seq n).u1 y s) * (seq n).u2 y s =
            g s * psi1 R ((seq (n + 1)).u1 y s) * ((seq (n + 1)).u2 y s - (seq n).u2 y s) +
            g s * (psi1 R ((seq (n + 1)).u1 y s) - psi1 R ((seq n).u1 y s)) * (seq n).u2 y s := by ring
        rw [hdecomp]
        have ht1 : |g s * psi1 R ((seq (n + 1)).u1 y s) * ((seq (n + 1)).u2 y s - (seq n).u2 y s)| ≤
            C * ((D2 + (n : ℝ) * K2) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by
          rw [abs_mul, abs_mul]
          have h1 : |g s| * |psi1 R ((seq (n + 1)).u1 y s)| ≤ C := by
            calc |g s| * |psi1 R ((seq (n + 1)).u1 y s)|
                ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi1 _) (abs_nonneg _) zero_le_one
              _ = C := one_mul _
          exact mul_le_mul h1 (ih y s hs) (abs_nonneg _) hC_pos.le
        have ht2 : |g s * (psi1 R ((seq (n + 1)).u1 y s) - psi1 R ((seq n).u1 y s)) * (seq n).u2 y s| ≤
            C * (K2 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by
          rw [abs_mul, abs_mul]
          have h1 : |g s| * |psi1 R ((seq (n + 1)).u1 y s) - psi1 R ((seq n).u1 y s)| ≤
              C * (D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by
            calc |g s| * |psi1 R ((seq (n + 1)).u1 y s) - psi1 R ((seq n).u1 y s)|
                ≤ 1 * (C * |(seq (n + 1)).u1 y s - (seq n).u1 y s|) :=
                  mul_le_mul (hg_abs s hs) (hpsi1_lip _ _) (abs_nonneg _) zero_le_one
              _ = C * |(seq (n + 1)).u1 y s - (seq n).u1 y s| := one_mul _
              _ ≤ C * (D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by gcongr; exact hu1_diff n y s hs
          have h2 := mul_le_mul h1 (hu2_unif n y s hs) (abs_nonneg _) (by positivity)
          calc |g s| * |psi1 R ((seq (n + 1)).u1 y s) - psi1 R ((seq n).u1 y s)| * |(seq n).u2 y s|
              ≤ C * (D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) * B2 := h2
            _ = C * (K2 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by simp only [K2]; ring
        calc |g s * psi1 R ((seq (n + 1)).u1 y s) * ((seq (n + 1)).u2 y s - (seq n).u2 y s) +
                g s * (psi1 R ((seq (n + 1)).u1 y s) - psi1 R ((seq n).u1 y s)) * (seq n).u2 y s|
            ≤ |g s * psi1 R ((seq (n + 1)).u1 y s) * ((seq (n + 1)).u2 y s - (seq n).u2 y s)| +
              |g s * (psi1 R ((seq (n + 1)).u1 y s) - psi1 R ((seq n).u1 y s)) * (seq n).u2 y s| := abs_add_le _ _
          _ ≤ C * ((D2 + (n : ℝ) * K2) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) +
              C * (K2 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := add_le_add ht1 ht2
          _ = A * Real.exp (lam * s) := by simp only [A]; ring
      have hres := hduhamelX_le diff_f A hA hdfc hdf_b x t ht
      calc |duhamelX diff_f x t|
          ≤ A * (3 / Real.sqrt lam) * Real.exp (lam * t) := hres
        _ = (3 * C / Real.sqrt lam) * (((D2 + (n : ℝ) * K2) + K2) * (1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by
            simp only [A]; ring
        _ ≤ (1 / 2 : ℝ) * (((D2 + (n : ℝ) * K2) + K2) * (1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by gcongr
        _ = (D2 + ((n + 1 : ℕ) : ℝ) * K2) * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam * t) := by
            push_cast; rw [pow_succ]; ring
  -- Step 3: Uniform bound and convergence of u3
  let M3_eff : ℝ := M3 + C * B2 ^ 2 * (3 / Real.sqrt lam)
  have hM3_eff : 0 ≤ M3_eff := by positivity
  have hu3_bound : ∀ n x, ∀ t ∈ Icc (0 : ℝ) T,
      |(seq n).u3 x t| ≤ 2 * M3_eff * Real.exp (lam * t) := by
    intro n
    induction n with
    | zero =>
      intro x t ht
      have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (by nlinarith [ht.1])
      simp only [seq, picardSeq]
      calc |u₀3 x| ≤ M3 := hM3 x
        _ ≤ M3_eff := by simp only [M3_eff]; linarith [show 0 ≤ C * B2 ^ 2 * (3 / Real.sqrt lam) by positivity]
        _ ≤ 2 * M3_eff * 1 := by linarith
        _ ≤ 2 * M3_eff * Real.exp (lam * t) := by gcongr
    | succ n ih =>
      intro x t ht
      simp only [seq, picardSeq, picardStep]
      let f2 : ℝ → ℝ → ℝ := fun y s =>
        g s * (psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2 + psi1 R ((seq n).u1 y s) * (seq n).u3 y s)
      have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
        hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
      have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hR z).continuousAt
      have hpsi2_c : Continuous (psi2 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi2 hR z).continuousAt
      have hf2c : ContinuousOn (fun p : ℝ × ℝ => f2 p.1 p.2) (univ ×ˢ Icc 0 T) :=
        hg_cT.mul (((hpsi2_c.comp_continuousOn (hgood n).cont1).mul ((hgood n).cont2.pow 2)).add
          ((hpsi1_c.comp_continuousOn (hgood n).cont1).mul (hgood n).cont3))
      have hf2b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T,
          |f2 y s| ≤ (C * B2 ^ 2 + C * (2 * M3_eff)) * Real.exp (lam * s) := fun y s hs => by
        simp only [f2]; rw [abs_mul]
        have hsq : ((seq n).u2 y s) ^ 2 ≤ B2 ^ 2 := by
          have := hu2_unif n y s hs; nlinarith [abs_le.mp this]
        have hexp : 1 ≤ Real.exp (lam * s) := Real.one_le_exp (by nlinarith [hs.1])
        have h1 : |psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2| ≤ C * B2 ^ 2 * Real.exp (lam * s) := by
          rw [abs_mul, abs_pow, sq_abs]
          calc |psi2 R _| * ((seq n).u2 y s) ^ 2 ≤ C * B2 ^ 2 :=
                mul_le_mul (hpsi2 _) hsq (sq_nonneg _) hC_pos.le
            _ = C * B2 ^ 2 * 1 := (mul_one _).symm
            _ ≤ C * B2 ^ 2 * Real.exp (lam * s) := by gcongr
        have h2 : |psi1 R ((seq n).u1 y s) * (seq n).u3 y s| ≤ C * (2 * M3_eff) * Real.exp (lam * s) := by
          rw [abs_mul]
          calc |psi1 R _| * |(seq n).u3 y s| ≤ C * (2 * M3_eff * Real.exp (lam * s)) :=
                mul_le_mul (hpsi1 _) (ih y s hs) (abs_nonneg _) hC_pos.le
            _ = C * (2 * M3_eff) * Real.exp (lam * s) := by ring
        have h3 : |psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2 + psi1 R ((seq n).u1 y s) * (seq n).u3 y s| ≤
            (C * B2 ^ 2 + C * (2 * M3_eff)) * Real.exp (lam * s) := by
          have := abs_add_le (psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2) (psi1 R ((seq n).u1 y s) * (seq n).u3 y s)
          linarith
        calc |g s| * |psi2 R _ * _ ^ 2 + psi1 R _ * _|
            ≤ 1 * ((C * B2 ^ 2 + C * (2 * M3_eff)) * Real.exp (lam * s)) :=
              mul_le_mul (hg_abs s hs) h3 (abs_nonneg _) zero_le_one
          _ = (C * B2 ^ 2 + C * (2 * M3_eff)) * Real.exp (lam * s) := one_mul _
      have hres := hduhamelX_le f2 (C * B2 ^ 2 + C * (2 * M3_eff)) (by positivity) hf2c hf2b x t ht
      have hh : |heat u₀3 x t| ≤ M3 := heat_bound hu₀3_c hM3 x
      have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (by nlinarith [ht.1])
      calc |heat u₀3 x t + duhamelX f2 x t|
          ≤ |heat u₀3 x t| + |duhamelX f2 x t| := abs_add_le _ _
        _ ≤ M3 * Real.exp (lam * t) + (C * B2 ^ 2 + C * (2 * M3_eff)) * (3 / Real.sqrt lam) * Real.exp (lam * t) := by
            have : M3 ≤ M3 * Real.exp (lam * t) := by nlinarith
            linarith
        _ = M3_eff * Real.exp (lam * t) + (3 * C / Real.sqrt lam) * (2 * M3_eff) * Real.exp (lam * t) := by
            simp only [M3_eff]; ring
        _ ≤ M3_eff * Real.exp (lam * t) + (1 / 2 : ℝ) * (2 * M3_eff) * Real.exp (lam * t) := by gcongr
        _ = 2 * M3_eff * Real.exp (lam * t) := by ring
  let B3 : ℝ := 2 * M3_eff * Real.exp (lam * T)
  have hB3_0 : 0 ≤ B3 := by positivity
  have hu3_unif : ∀ n x, ∀ t ∈ Icc (0 : ℝ) T, |(seq n).u3 x t| ≤ B3 := fun n x t ht => by
    calc |(seq n).u3 x t| ≤ 2 * M3_eff * Real.exp (lam * t) := hu3_bound n x t ht
      _ ≤ 2 * M3_eff * Real.exp (lam * T) := by gcongr; exact ht.2
  -- Convergence of u3
  let D3 : ℝ := 2 * B3
  have hD3_0 : 0 ≤ D3 := by positivity
  have hD3 : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, |(seq 1).u3 x t - (seq 0).u3 x t| ≤ D3 * Real.exp (lam * t) := fun x t ht => by
    have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (by nlinarith [ht.1])
    calc |(seq 1).u3 x t - (seq 0).u3 x t|
        ≤ |(seq 1).u3 x t| + |(seq 0).u3 x t| := abs_sub _ _
      _ ≤ B3 + B3 := add_le_add (hu3_unif 1 x t ht) (hu3_unif 0 x t ht)
      _ = D3 * 1 := by simp only [D3]; ring
      _ ≤ D3 * Real.exp (lam * t) := by gcongr
  let K3a : ℝ := B2 ^ 2 * D1 + 2 * B2 * D2 + B3 * D1
  let K3b : ℝ := 2 * B2 * K2
  have hK3a_0 : 0 ≤ K3a := by positivity
  have hK3b_0 : 0 ≤ K3b := by positivity
  have hu3_diff : ∀ n x, ∀ t ∈ Icc (0 : ℝ) T,
      |(seq (n + 1)).u3 x t - (seq n).u3 x t| ≤
        (D3 + (n : ℝ) * K3a + (n : ℝ) ^ 2 * K3b) * ((1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by
    intro n
    induction n with
    | zero => simpa using hD3
    | succ n ih =>
      intro x t ht
      let diff_f : ℝ → ℝ → ℝ := fun y s =>
        g s * (psi2 R ((seq (n + 1)).u1 y s) * ((seq (n + 1)).u2 y s) ^ 2 +
               psi1 R ((seq (n + 1)).u1 y s) * (seq (n + 1)).u3 y s) -
        g s * (psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2 +
               psi1 R ((seq n).u1 y s) * (seq n).u3 y s)
      have hdiff_eq : (seq (n + 2)).u3 x t - (seq (n + 1)).u3 x t = duhamelX diff_f x t := by
        simp only [seq, picardSeq, picardStep]
        have h1 : heat u₀3 x t + duhamelX (fun y s => g s * (psi2 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s) *
              ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u2 y s) ^ 2 +
              psi1 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s) * (picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u3 y s)) x t -
            (heat u₀3 x t + duhamelX (fun y s => g s * (psi2 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s) *
              ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u2 y s) ^ 2 +
              psi1 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s) * (picardSeq u₀ u₀1 u₀2 u₀3 g R n).u3 y s)) x t) =
            duhamelX (fun y s => g s * (psi2 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s) *
              ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u2 y s) ^ 2 +
              psi1 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u1 y s) * (picardSeq u₀ u₀1 u₀2 u₀3 g R (n + 1)).u3 y s)) x t -
            duhamelX (fun y s => g s * (psi2 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s) *
              ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u2 y s) ^ 2 +
              psi1 R ((picardSeq u₀ u₀1 u₀2 u₀3 g R n).u1 y s) * (picardSeq u₀ u₀1 u₀2 u₀3 g R n).u3 y s)) x t := by ring
        refine h1.trans ?_
        unfold duhamelX
        have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
          hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
        have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hR z).continuousAt
        have hpsi2_c : Continuous (psi2 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi2 hR z).continuousAt
        have hfa : ContinuousOn (fun p : ℝ × ℝ => g p.2 * (psi2 R ((seq (n + 1)).u1 p.1 p.2) * ((seq (n + 1)).u2 p.1 p.2) ^ 2 +
            psi1 R ((seq (n + 1)).u1 p.1 p.2) * (seq (n + 1)).u3 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
          hg_cT.mul (((hpsi2_c.comp_continuousOn (hgood (n + 1)).cont1).mul ((hgood (n + 1)).cont2.pow 2)).add
            ((hpsi1_c.comp_continuousOn (hgood (n + 1)).cont1).mul (hgood (n + 1)).cont3))
        have hfb : ContinuousOn (fun p : ℝ × ℝ => g p.2 * (psi2 R ((seq n).u1 p.1 p.2) * ((seq n).u2 p.1 p.2) ^ 2 +
            psi1 R ((seq n).u1 p.1 p.2) * (seq n).u3 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
          hg_cT.mul (((hpsi2_c.comp_continuousOn (hgood n).cont1).mul ((hgood n).cont2.pow 2)).add
            ((hpsi1_c.comp_continuousOn (hgood n).cont1).mul (hgood n).cont3))
        have hba : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * (psi2 R ((seq (n + 1)).u1 y s) * ((seq (n + 1)).u2 y s) ^ 2 +
            psi1 R ((seq (n + 1)).u1 y s) * (seq (n + 1)).u3 y s)| ≤ C * B2 ^ 2 + C * B3 := fun y s hs => by
          rw [abs_mul]
          have hsq : ((seq (n + 1)).u2 y s) ^ 2 ≤ B2 ^ 2 := by nlinarith [abs_le.mp (hu2_unif (n + 1) y s hs)]
          have h1 : |psi2 R ((seq (n + 1)).u1 y s) * ((seq (n + 1)).u2 y s) ^ 2| ≤ C * B2 ^ 2 := by
            rw [abs_mul, abs_pow, sq_abs]; exact mul_le_mul (hpsi2 _) hsq (sq_nonneg _) hC_pos.le
          have h2 : |psi1 R ((seq (n + 1)).u1 y s) * (seq (n + 1)).u3 y s| ≤ C * B3 := by
            rw [abs_mul]; exact mul_le_mul (hpsi1 _) (hu3_unif (n + 1) y s hs) (abs_nonneg _) hC_pos.le
          have h3 := le_trans (abs_add_le _ _) (add_le_add h1 h2)
          calc |g s| * |_| ≤ 1 * (C * B2 ^ 2 + C * B3) := mul_le_mul (hg_abs s hs) h3 (abs_nonneg _) zero_le_one
            _ = C * B2 ^ 2 + C * B3 := one_mul _
        have hbb : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * (psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2 +
            psi1 R ((seq n).u1 y s) * (seq n).u3 y s)| ≤ C * B2 ^ 2 + C * B3 := fun y s hs => by
          rw [abs_mul]
          have hsq : ((seq n).u2 y s) ^ 2 ≤ B2 ^ 2 := by nlinarith [abs_le.mp (hu2_unif n y s hs)]
          have h1 : |psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2| ≤ C * B2 ^ 2 := by
            rw [abs_mul, abs_pow, sq_abs]; exact mul_le_mul (hpsi2 _) hsq (sq_nonneg _) hC_pos.le
          have h2 : |psi1 R ((seq n).u1 y s) * (seq n).u3 y s| ≤ C * B3 := by
            rw [abs_mul]; exact mul_le_mul (hpsi1 _) (hu3_unif n y s hs) (abs_nonneg _) hC_pos.le
          have h3 := le_trans (abs_add_le _ _) (add_le_add h1 h2)
          calc |g s| * |_| ≤ 1 * (C * B2 ^ 2 + C * B3) := mul_le_mul (hg_abs s hs) h3 (abs_nonneg _) zero_le_one
            _ = C * B2 ^ 2 + C * B3 := one_mul _
        rw [← intervalIntegral.integral_sub
          (intervalIntegrable_heatX hT.le hfa hba ht) (intervalIntegrable_heatX hT.le hfb hbb ht)]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with s hst hs
        rw [Set.uIoc_of_le ht.1] at hs
        have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
        have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
        unfold heatX; rw [if_pos hts, if_pos hts, if_pos hts]
        have hf1c : Continuous (fun y => g s * (psi2 R ((seq (n + 1)).u1 y s) * ((seq (n + 1)).u2 y s) ^ 2 +
            psi1 R ((seq (n + 1)).u1 y s) * (seq (n + 1)).u3 y s)) :=
          hfa.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        have hf2c : Continuous (fun y => g s * (psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2 +
            psi1 R ((seq n).u1 y s) * (seq n).u3 y s)) :=
          hfb.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
        rw [← integral_sub (integrable_Kx_mul hts hf1c (fun y => hba y s hsIcc) x)
          (integrable_Kx_mul hts hf2c (fun y => hbb y s hsIcc) x)]
        congr 1; ext y; simp only [diff_f]; ring
      rw [hdiff_eq]
      have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
        hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
      have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hR z).continuousAt
      have hpsi2_c : Continuous (psi2 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi2 hR z).continuousAt
      have hdfc : ContinuousOn (fun p : ℝ × ℝ => diff_f p.1 p.2) (univ ×ˢ Icc 0 T) :=
        (hg_cT.mul (((hpsi2_c.comp_continuousOn (hgood (n + 1)).cont1).mul ((hgood (n + 1)).cont2.pow 2)).add
          ((hpsi1_c.comp_continuousOn (hgood (n + 1)).cont1).mul (hgood (n + 1)).cont3))).sub
        (hg_cT.mul (((hpsi2_c.comp_continuousOn (hgood n).cont1).mul ((hgood n).cont2.pow 2)).add
          ((hpsi1_c.comp_continuousOn (hgood n).cont1).mul (hgood n).cont3)))
      let A := C * (D3 + ((n + 1 : ℕ) : ℝ) * K3a + ((n + 1 : ℕ) : ℝ) ^ 2 * K3b) * ((1 / 2 : ℝ) ^ n)
      have hA : 0 ≤ A := by positivity
      have hdf_b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |diff_f y s| ≤ A * Real.exp (lam * s) := fun y s hs => by
        simp only [diff_f]
        rw [← mul_sub, abs_mul]
        set a1 := (seq (n + 1)).u1 y s
        set b1 := (seq n).u1 y s
        set a2 := (seq (n + 1)).u2 y s
        set b2 := (seq n).u2 y s
        set a3 := (seq (n + 1)).u3 y s
        set b3 := (seq n).u3 y s
        have hdecomp : (psi2 R a1 * a2 ^ 2 + psi1 R a1 * a3) - (psi2 R b1 * b2 ^ 2 + psi1 R b1 * b3) =
            (psi2 R a1 - psi2 R b1) * a2 ^ 2 + psi2 R b1 * ((a2 + b2) * (a2 - b2)) +
            (psi1 R a1 - psi1 R b1) * b3 + psi1 R a1 * (a3 - b3) := by ring
        rw [hdecomp]
        have ha2_sq : a2 ^ 2 ≤ B2 ^ 2 := by nlinarith [abs_le.mp (hu2_unif (n + 1) y s hs)]
        have ht1 : |(psi2 R a1 - psi2 R b1) * a2 ^ 2| ≤ C * (B2 ^ 2 * D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by
          rw [abs_mul, abs_pow, sq_abs]
          have h1 : |psi2 R a1 - psi2 R b1| ≤ C * (D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) :=
            le_trans (hpsi2_lip a1 b1) (mul_le_mul_of_nonneg_left (hu1_diff n y s hs) hC_pos.le)
          have h2 := mul_le_mul h1 ha2_sq (sq_nonneg _) (by positivity)
          exact le_trans h2 (le_of_eq (by ring))
        have ht2 : |psi2 R b1 * ((a2 + b2) * (a2 - b2))| ≤
            C * (2 * B2 * (D2 + (n : ℝ) * K2) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by
          rw [abs_mul, abs_mul]
          have hsum : |a2 + b2| ≤ 2 * B2 := by
            calc |a2 + b2| ≤ |a2| + |b2| := abs_add_le _ _
              _ ≤ B2 + B2 := add_le_add (hu2_unif (n + 1) y s hs) (hu2_unif n y s hs)
              _ = 2 * B2 := by ring
          have hprod := mul_le_mul hsum (hu2_diff n y s hs) (abs_nonneg _) (by positivity)
          have h3 := mul_le_mul (hpsi2 b1) hprod (by positivity) hC_pos.le
          exact le_trans h3 (le_of_eq (by ring))
        have ht3 : |(psi1 R a1 - psi1 R b1) * b3| ≤ C * (B3 * D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by
          rw [abs_mul]
          have h1 : |psi1 R a1 - psi1 R b1| ≤ C * (D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) :=
            le_trans (hpsi1_lip a1 b1) (mul_le_mul_of_nonneg_left (hu1_diff n y s hs) hC_pos.le)
          have h2 := mul_le_mul h1 (hu3_unif n y s hs) (abs_nonneg _) (by positivity)
          exact le_trans h2 (le_of_eq (by ring))
        have ht4 : |psi1 R a1 * (a3 - b3)| ≤
            C * ((D3 + (n : ℝ) * K3a + (n : ℝ) ^ 2 * K3b) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) := by
          rw [abs_mul]
          have h1 := mul_le_mul (hpsi1 a1) (ih y s hs) (abs_nonneg _) hC_pos.le
          exact h1
        have hsum_all : |(psi2 R a1 - psi2 R b1) * a2 ^ 2 + psi2 R b1 * ((a2 + b2) * (a2 - b2)) +
            (psi1 R a1 - psi1 R b1) * b3 + psi1 R a1 * (a3 - b3)| ≤ A * Real.exp (lam * s) := by
          have htri1 := abs_add_le ((psi2 R a1 - psi2 R b1) * a2 ^ 2 + psi2 R b1 * ((a2 + b2) * (a2 - b2)) +
            (psi1 R a1 - psi1 R b1) * b3) (psi1 R a1 * (a3 - b3))
          have htri2 := abs_add_le ((psi2 R a1 - psi2 R b1) * a2 ^ 2 + psi2 R b1 * ((a2 + b2) * (a2 - b2)))
            ((psi1 R a1 - psi1 R b1) * b3)
          have htri3 := abs_add_le ((psi2 R a1 - psi2 R b1) * a2 ^ 2) (psi2 R b1 * ((a2 + b2) * (a2 - b2)))
          have hnn : 0 ≤ C * (n : ℝ) * K3b * (1 / 2 : ℝ) ^ n * Real.exp (lam * s) := by positivity
          have hnn2 : 0 ≤ C * K3b * (1 / 2 : ℝ) ^ n * Real.exp (lam * s) := by positivity
          have hA_exp : A * Real.exp (lam * s) =
              C * (D3 + ((n : ℝ) + 1) * K3a + ((n : ℝ) + 1) ^ 2 * K3b) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s) := by
            simp only [A]; push_cast; ring
          rw [hA_exp]
          have hcomb : C * (B2 ^ 2 * D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) +
              C * (2 * B2 * (D2 + (n : ℝ) * K2) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) +
              C * (B3 * D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) +
              C * ((D3 + (n : ℝ) * K3a + (n : ℝ) ^ 2 * K3b) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s)) =
              C * (D3 + ((n : ℝ) + 1) * K3a + ((n : ℝ) ^ 2 + (n : ℝ)) * K3b) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s) := by
            simp only [K3a, K3b]; ring
          have hle_poly : ((n : ℝ) ^ 2 + (n : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          have hle_big : C * (D3 + ((n : ℝ) + 1) * K3a + ((n : ℝ) ^ 2 + (n : ℝ)) * K3b) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s) ≤
              C * (D3 + ((n : ℝ) + 1) * K3a + ((n : ℝ) + 1) ^ 2 * K3b) * (1 / 2 : ℝ) ^ n * Real.exp (lam * s) := by
            gcongr
          linarith
        calc |g s| * |_| ≤ 1 * (A * Real.exp (lam * s)) :=
              mul_le_mul (hg_abs s hs) hsum_all (abs_nonneg _) zero_le_one
          _ = A * Real.exp (lam * s) := one_mul _
      have hres := hduhamelX_le diff_f A hA hdfc hdf_b x t ht
      calc |duhamelX diff_f x t|
          ≤ A * (3 / Real.sqrt lam) * Real.exp (lam * t) := hres
        _ = (3 * C / Real.sqrt lam) * ((D3 + ((n + 1 : ℕ) : ℝ) * K3a + ((n + 1 : ℕ) : ℝ) ^ 2 * K3b) *
              (1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by simp only [A]; ring
        _ ≤ (1 / 2 : ℝ) * ((D3 + ((n + 1 : ℕ) : ℝ) * K3a + ((n + 1 : ℕ) : ℝ) ^ 2 * K3b) *
              (1 / 2 : ℝ) ^ n) * Real.exp (lam * t) := by gcongr
        _ = (D3 + ((n + 1 : ℕ) : ℝ) * K3a + ((n + 1 : ℕ) : ℝ) ^ 2 * K3b) * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam * t) := by
            rw [pow_succ]; ring
  -- Step 4: Extract uniform limits U, U1, U2, U3 on univ ×ˢ Icc 0 T
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  let E : ℝ := Real.exp (lam * T)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  obtain ⟨U1p, hU1_unif⟩ := exists_tendstoUniformlyOn_of_summable (S := S)
    (f := fun n (p : ℝ × ℝ) => (seq n).u1 p.1 p.2)
    (b := fun n => D1 * E * ((1 / 2 : ℝ) ^ n))
    ((summable_nat_pow_mul_half_pow 0).mul_left (D1 * E) |>.congr fun n => by simp)
    (fun n ⟨x, t⟩ ⟨_, ht⟩ => by
      calc |(seq (n + 1)).u1 x t - (seq n).u1 x t|
          ≤ D1 * (1 / 2 : ℝ) ^ n * Real.exp (lam * t) := hu1_diff n x t ht
        _ ≤ D1 * (1 / 2 : ℝ) ^ n * E := by gcongr; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
        _ = D1 * E * (1 / 2 : ℝ) ^ n := by ring)
  obtain ⟨Up, hU_unif⟩ := exists_tendstoUniformlyOn_of_summable (S := S)
    (f := fun n (p : ℝ × ℝ) => (seq (n + 1)).u p.1 p.2)
    (b := fun n => (C * D1 / lam) * E * ((1 / 2 : ℝ) ^ n))
    ((summable_nat_pow_mul_half_pow 0).mul_left ((C * D1 / lam) * E) |>.congr fun n => by simp)
    (fun n ⟨x, t⟩ ⟨_, ht⟩ => by
      calc |(seq (n + 2)).u x t - (seq (n + 1)).u x t|
          ≤ (C * D1 / lam) * (1 / 2 : ℝ) ^ n * Real.exp (lam * t) := hu0_diff n x t ht
        _ ≤ (C * D1 / lam) * (1 / 2 : ℝ) ^ n * E := by gcongr; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
        _ = (C * D1 / lam) * E * (1 / 2 : ℝ) ^ n := by ring)
  obtain ⟨U2p, hU2_unif⟩ := exists_tendstoUniformlyOn_of_summable (S := S)
    (f := fun n (p : ℝ × ℝ) => (seq n).u2 p.1 p.2)
    (b := fun n => (D2 * E) * ((1 / 2 : ℝ) ^ n) + (K2 * E) * ((n : ℝ) * ((1 / 2 : ℝ) ^ n)))
    (((summable_nat_pow_mul_half_pow 0).mul_left (D2 * E) |>.congr fun n => by simp).add
      ((summable_nat_pow_mul_half_pow 1).mul_left (K2 * E) |>.congr fun n => by simp [pow_one]))
    (fun n ⟨x, t⟩ ⟨_, ht⟩ => by
      calc |(seq (n + 1)).u2 x t - (seq n).u2 x t|
          ≤ (D2 + (n : ℝ) * K2) * (1 / 2 : ℝ) ^ n * Real.exp (lam * t) := hu2_diff n x t ht
        _ ≤ (D2 + (n : ℝ) * K2) * (1 / 2 : ℝ) ^ n * E := by gcongr; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
        _ = (D2 * E) * (1 / 2 : ℝ) ^ n + (K2 * E) * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := by ring)
  obtain ⟨U3p, hU3_unif⟩ := exists_tendstoUniformlyOn_of_summable (S := S)
    (f := fun n (p : ℝ × ℝ) => (seq n).u3 p.1 p.2)
    (b := fun n => (D3 * E) * ((1 / 2 : ℝ) ^ n) + (K3a * E) * ((n : ℝ) * ((1 / 2 : ℝ) ^ n)) +
        (K3b * E) * (((n : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ n)))
    ((((summable_nat_pow_mul_half_pow 0).mul_left (D3 * E) |>.congr fun n => by simp).add
      ((summable_nat_pow_mul_half_pow 1).mul_left (K3a * E) |>.congr fun n => by simp [pow_one])).add
      ((summable_nat_pow_mul_half_pow 2).mul_left (K3b * E) |>.congr fun n => by simp))
    (fun n ⟨x, t⟩ ⟨_, ht⟩ => by
      calc |(seq (n + 1)).u3 x t - (seq n).u3 x t|
          ≤ (D3 + (n : ℝ) * K3a + (n : ℝ) ^ 2 * K3b) * (1 / 2 : ℝ) ^ n * Real.exp (lam * t) := hu3_diff n x t ht
        _ ≤ (D3 + (n : ℝ) * K3a + (n : ℝ) ^ 2 * K3b) * (1 / 2 : ℝ) ^ n * E := by gcongr; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
        _ = (D3 * E) * (1 / 2 : ℝ) ^ n + (K3a * E) * ((n : ℝ) * (1 / 2 : ℝ) ^ n) +
            (K3b * E) * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring)
  let st : PicardState :=
    { u := fun x t => Up (x, t)
      u1 := fun x t => U1p (x, t)
      u2 := fun x t => U2p (x, t)
      u3 := fun x t => U3p (x, t) }
  -- Verify GoodState for st
  have hst_cont0 : ContinuousOn (fun p : ℝ × ℝ => st.u p.1 p.2) S :=
    hU_unif.continuousOn (Filter.Frequently.of_forall fun n => (hgood (n + 1)).cont0)
  have hst_cont1 : ContinuousOn (fun p : ℝ × ℝ => st.u1 p.1 p.2) S :=
    hU1_unif.continuousOn (Filter.Frequently.of_forall fun n => (hgood n).cont1)
  have hst_cont2 : ContinuousOn (fun p : ℝ × ℝ => st.u2 p.1 p.2) S :=
    hU2_unif.continuousOn (Filter.Frequently.of_forall fun n => (hgood n).cont2)
  have hst_cont3 : ContinuousOn (fun p : ℝ × ℝ => st.u3 p.1 p.2) S :=
    hU3_unif.continuousOn (Filter.Frequently.of_forall fun n => (hgood n).cont3)
  have hst_per0 : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => st.u x t) (2 * L) := fun t ht x => by
    have h1 := hU_unif.tendsto_at (x := (x + 2 * L, t)) ⟨trivial, ht⟩
    have h2 := hU_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩
    have heq : (fun n => (seq (n + 1)).u (x + 2 * L) t) = fun n => (seq (n + 1)).u x t :=
      funext fun n => (hgood (n + 1)).per0 t ht x
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hst_per1 : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => st.u1 x t) (2 * L) := fun t ht x => by
    have h1 := hU1_unif.tendsto_at (x := (x + 2 * L, t)) ⟨trivial, ht⟩
    have h2 := hU1_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩
    have heq : (fun n => (seq n).u1 (x + 2 * L) t) = fun n => (seq n).u1 x t :=
      funext fun n => (hgood n).per1 t ht x
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hst_per2 : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => st.u2 x t) (2 * L) := fun t ht x => by
    have h1 := hU2_unif.tendsto_at (x := (x + 2 * L, t)) ⟨trivial, ht⟩
    have h2 := hU2_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩
    have heq : (fun n => (seq n).u2 (x + 2 * L) t) = fun n => (seq n).u2 x t :=
      funext fun n => (hgood n).per2 t ht x
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hst_per3 : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (fun x => st.u3 x t) (2 * L) := fun t ht x => by
    have h1 := hU3_unif.tendsto_at (x := (x + 2 * L, t)) ⟨trivial, ht⟩
    have h2 := hU3_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩
    have heq : (fun n => (seq n).u3 (x + 2 * L) t) = fun n => (seq n).u3 x t :=
      funext fun n => (hgood n).per3 t ht x
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hU1_unif_shift : TendstoUniformlyOn (fun n (p : ℝ × ℝ) => (seq (n + 1)).u1 p.1 p.2) U1p atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hU1_unif ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hU1_unif ε hε)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn p hp => hN (n + 1) (by omega) p hp⟩
  have hst_hd1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasDerivAt (fun y => st.u y t) (st.u1 x t) x := fun t ht x => by
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_univ
      (f := fun n y => (seq (n + 1)).u y t) (f' := fun n y => (seq (n + 1)).u1 y t)
      (g := fun y => st.u y t) (g' := fun y => st.u1 y t) (x := x)
      ?_ (Filter.Eventually.of_forall fun n y _ => (hgood (n + 1)).hd1 t ht y)
      (fun y _ => hU_unif.tendsto_at (x := (y, t)) ⟨trivial, ht⟩) trivial
    rw [Metric.tendstoUniformlyOn_iff] at hU1_unif_shift ⊢
    intro ε hε
    filter_upwards [hU1_unif_shift ε hε] with n hn y _
    exact hn (y, t) ⟨trivial, ht⟩
  have hst_hd2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasDerivAt (fun y => st.u1 y t) (st.u2 x t) x := fun t ht x => by
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_univ
      (f := fun n y => (seq n).u1 y t) (f' := fun n y => (seq n).u2 y t)
      (g := fun y => st.u1 y t) (g' := fun y => st.u2 y t) (x := x)
      ?_ (Filter.Eventually.of_forall fun n y _ => (hgood n).hd2 t ht y)
      (fun y _ => hU1_unif.tendsto_at (x := (y, t)) ⟨trivial, ht⟩) trivial
    rw [Metric.tendstoUniformlyOn_iff] at hU2_unif ⊢
    intro ε hε
    filter_upwards [hU2_unif ε hε] with n hn y _
    exact hn (y, t) ⟨trivial, ht⟩
  have hst_hd3 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, HasDerivAt (fun y => st.u2 y t) (st.u3 x t) x := fun t ht x => by
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_univ
      (f := fun n y => (seq n).u2 y t) (f' := fun n y => (seq n).u3 y t)
      (g := fun y => st.u2 y t) (g' := fun y => st.u3 y t) (x := x)
      ?_ (Filter.Eventually.of_forall fun n y _ => (hgood n).hd3 t ht y)
      (fun y _ => hU2_unif.tendsto_at (x := (y, t)) ⟨trivial, ht⟩) trivial
    rw [Metric.tendstoUniformlyOn_iff] at hU3_unif ⊢
    intro ε hε
    filter_upwards [hU3_unif ε hε] with n hn y _
    exact hn (y, t) ⟨trivial, ht⟩
  have hst_good : GoodState (2 * L) T st :=
    ⟨hst_cont0, hst_cont1, hst_cont2, hst_cont3, hst_per0, hst_per1, hst_per2, hst_per3,
     hst_hd1, hst_hd2, hst_hd3⟩
  -- Pass to the limit in the Duhamel equations
  have hduhamel_lim : ∀ (fn : ℕ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      (∀ n, ContinuousOn (fun p : ℝ × ℝ => fn n p.1 p.2) S) →
      (∀ n, ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => fn n y s) (2 * L)) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) S →
      (∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => f y s) (2 * L)) →
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) => fn n p.1 p.2) (fun p => f p.1 p.2) atTop S →
      ∀ x, ∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun n => duhamel (fn n) x t) atTop (𝓝 (duhamel f x t)) := by
    intro fn f hfn_c hfn_p hf_c hf_p hunif x t ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨M_f, _, hM_f⟩ := periodic_param_exists_bound hP hT.le hf_c hf_p
    filter_upwards [hunif (ε / (T + 1)) (by positivity)] with n hn
    have hdiff_c : ContinuousOn (fun p : ℝ × ℝ => fn n p.1 p.2 - f p.1 p.2) S := (hfn_c n).sub hf_c
    have hdiff_p : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => fn n y s - f y s) (2 * L) :=
      fun s hs => periodic_comp2 (hfn_p n s hs) (hf_p s hs) (fun a b => a - b)
    have hdiff_b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |fn n y s - f y s| ≤ ε / (T + 1) := fun y s hs => by
      have := hn (y, s) ⟨trivial, hs⟩
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this.le
    obtain ⟨M_fn, _, hM_fn⟩ := periodic_param_exists_bound hP hT.le (hfn_c n) (hfn_p n)
    have hsub : duhamel (fn n) x t - duhamel f x t = duhamel (fun y s => fn n y s - f y s) x t := by
      unfold duhamel
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_heat hP hT.le (hfn_c n) (hfn_p n) hM_fn ht)
        (intervalIntegrable_heat hP hT.le hf_c hf_p hM_f ht)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hst hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
      unfold heat; rw [if_pos hts, if_pos hts, if_pos hts]
      have hc1 : Continuous (fun y => fn n y s) :=
        (hfn_c n).comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
      have hc2 : Continuous (fun y => f y s) :=
        hf_c.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
      rw [← integral_sub (integrable_K_mul hts hc1 (fun y => hM_fn y s hsIcc) x)
        (integrable_K_mul hts hc2 (fun y => hM_f y s hsIcc) x)]
      congr 1; ext y; ring
    rw [Real.dist_eq, hsub]
    have hle : |duhamel (fun y s => fn n y s - f y s) x t| ≤ t * (ε / (T + 1)) := by
      unfold duhamel
      calc |∫ s in (0 : ℝ)..t, heat (fun y => fn n y s - f y s) x (t - s)|
          ≤ ∫ s in (0 : ℝ)..t, |heat (fun y => fn n y s - f y s) x (t - s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, (ε / (T + 1)) := by
            refine intervalIntegral.integral_mono_on ht.1
              (intervalIntegrable_heat hP hT.le hdiff_c hdiff_p hdiff_b ht).abs
              intervalIntegrable_const (fun s ⟨hs0, hsle⟩ => ?_)
            have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0, le_trans hsle ht.2⟩
            have hcs : Continuous (fun y => fn n y s - f y s) :=
              hdiff_c.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
            exact heat_bound hcs (fun y => hdiff_b y s hsIcc) x
        _ = t * (ε / (T + 1)) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hlt : t * (ε / (T + 1)) < ε := by
      have : t / (T + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith [ht.2])
      calc t * (ε / (T + 1)) = (t / (T + 1)) * ε := by ring
        _ < 1 * ε := by gcongr
        _ = ε := one_mul _
    linarith
  have hduhamelX_lim : ∀ (fn : ℕ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      (∀ n, ContinuousOn (fun p : ℝ × ℝ => fn n p.1 p.2) S) →
      (∀ n, ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => fn n y s) (2 * L)) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) S →
      (∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => f y s) (2 * L)) →
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) => fn n p.1 p.2) (fun p => f p.1 p.2) atTop S →
      ∀ x, ∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun n => duhamelX (fn n) x t) atTop (𝓝 (duhamelX f x t)) := by
    intro fn f hfn_c hfn_p hf_c hf_p hunif x t ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨M_f, _, hM_f⟩ := periodic_param_exists_bound hP hT.le hf_c hf_p
    let K_den := 2 * Real.sqrt T / Real.sqrt Real.pi + 1
    filter_upwards [hunif (ε / K_den) (by positivity)] with n hn
    have hdiff_c : ContinuousOn (fun p : ℝ × ℝ => fn n p.1 p.2 - f p.1 p.2) S := (hfn_c n).sub hf_c
    have hdiff_b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |fn n y s - f y s| ≤ ε / K_den := fun y s hs => by
      have := hn (y, s) ⟨trivial, hs⟩
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this.le
    obtain ⟨M_fn, _, hM_fn⟩ := periodic_param_exists_bound hP hT.le (hfn_c n) (hfn_p n)
    have hsub : duhamelX (fn n) x t - duhamelX f x t = duhamelX (fun y s => fn n y s - f y s) x t := by
      unfold duhamelX
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_heatX hT.le (hfn_c n) hM_fn ht)
        (intervalIntegrable_heatX hT.le hf_c hM_f ht)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hst hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
      unfold heatX; rw [if_pos hts, if_pos hts, if_pos hts]
      have hc1 : Continuous (fun y => fn n y s) :=
        (hfn_c n).comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
      have hc2 : Continuous (fun y => f y s) :=
        hf_c.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
      rw [← integral_sub (integrable_Kx_mul hts hc1 (fun y => hM_fn y s hsIcc) x)
        (integrable_Kx_mul hts hc2 (fun y => hM_f y s hsIcc) x)]
      congr 1; ext y; ring
    rw [Real.dist_eq, hsub]
    have hle : |duhamelX (fun y s => fn n y s - f y s) x t| ≤ (ε / K_den) * (2 * Real.sqrt t / Real.sqrt Real.pi) := by
      unfold duhamelX
      calc |∫ s in (0 : ℝ)..t, heatX (fun y => fn n y s - f y s) x (t - s)|
          ≤ ∫ s in (0 : ℝ)..t, |heatX (fun y => fn n y s - f y s) x (t - s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, (ε / K_den) * (1 / Real.sqrt (Real.pi * (t - s))) := by
            refine intervalIntegral.integral_mono_ae_restrict ht.1
              (intervalIntegrable_heatX hT.le hdiff_c hdiff_b ht).abs
              ((intervalIntegrable_inv_sqrt_sub ht.1).const_mul (ε / K_den)) ?_
            have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
            rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
            filter_upwards [hne] with s hst ⟨hs0, hsle⟩
            have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hsle hst)
            have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0, le_trans hsle ht.2⟩
            have hcs : Continuous (fun y => fn n y s - f y s) :=
              hdiff_c.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
            have hb1 := heatX_bound hts hcs (fun y => hdiff_b y s hsIcc) x
            linarith [show ε / K_den / Real.sqrt (Real.pi * (t - s)) =
                (ε / K_den) * (1 / Real.sqrt (Real.pi * (t - s))) by ring]
        _ = (ε / K_den) * (2 * Real.sqrt t / Real.sqrt Real.pi) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral_inv_sqrt_sub ht.1]
    have hlt : (ε / K_den) * (2 * Real.sqrt t / Real.sqrt Real.pi) < ε := by
      have hsq : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt ht.2
      have h1 : 2 * Real.sqrt t / Real.sqrt Real.pi < K_den := by
        simp only [K_den]
        have : 2 * Real.sqrt t / Real.sqrt Real.pi ≤ 2 * Real.sqrt T / Real.sqrt Real.pi := by gcongr
        linarith
      have h2 : (2 * Real.sqrt t / Real.sqrt Real.pi) / K_den < 1 := (div_lt_one (by positivity)).mpr h1
      calc (ε / K_den) * (2 * Real.sqrt t / Real.sqrt Real.pi)
          = ((2 * Real.sqrt t / Real.sqrt Real.pi) / K_den) * ε := by ring
        _ < 1 * ε := by gcongr
        _ = ε := one_mul _
    linarith
  have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) S :=
    hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
  have hpsi_c : Continuous (psi R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi hR z).continuousAt
  have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hR z).continuousAt
  have hpsi2_c : Continuous (psi2 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi2 hR z).continuousAt
  -- Uniform convergence of nonlinearities f0, f1, f2
  have hf0_unif : TendstoUniformlyOn (fun n (p : ℝ × ℝ) => g p.2 * psi R ((seq n).u1 p.1 p.2))
      (fun p => g p.2 * psi R (st.u1 p.1 p.2)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hU1_unif ⊢
    intro ε hε
    filter_upwards [hU1_unif (ε / C) (by positivity)] with n hn ⟨x, s⟩ ⟨_, hs⟩
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have h1 := hn (x, s) ⟨trivial, hs⟩
    rw [Real.dist_eq] at h1
    calc |g s| * |psi R (st.u1 x s) - psi R ((seq n).u1 x s)|
        ≤ 1 * (C * |st.u1 x s - (seq n).u1 x s|) :=
          mul_le_mul (hg_abs s hs) (hpsi_lip _ _) (abs_nonneg _) zero_le_one
      _ = C * |st.u1 x s - (seq n).u1 x s| := one_mul _
      _ < C * (ε / C) := by gcongr
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨B2_st, _, hB2_st⟩ := periodic_param_exists_bound hP hT.le hst_cont2 hst_per2
  obtain ⟨B3_st, _, hB3_st⟩ := periodic_param_exists_bound hP hT.le hst_cont3 hst_per3
  have hf1_unif : TendstoUniformlyOn (fun n (p : ℝ × ℝ) => g p.2 * psi1 R ((seq n).u1 p.1 p.2) * (seq n).u2 p.1 p.2)
      (fun p => g p.2 * psi1 R (st.u1 p.1 p.2) * st.u2 p.1 p.2) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hU1_unif hU2_unif ⊢
    intro ε hε
    let K_f1 := C * (B2_st + 1)
    filter_upwards [hU1_unif (ε / (2 * K_f1)) (by positivity), hU2_unif (ε / (2 * C)) (by positivity)] with n hn1 hn2 ⟨x, s⟩ ⟨_, hs⟩
    have h1 := hn1 (x, s) ⟨trivial, hs⟩
    have h2 := hn2 (x, s) ⟨trivial, hs⟩
    rw [Real.dist_eq] at h1 h2 ⊢
    have hdec : g s * psi1 R (st.u1 x s) * st.u2 x s - g s * psi1 R ((seq n).u1 x s) * (seq n).u2 x s =
        g s * (psi1 R (st.u1 x s) - psi1 R ((seq n).u1 x s)) * st.u2 x s +
        g s * psi1 R ((seq n).u1 x s) * (st.u2 x s - (seq n).u2 x s) := by ring
    rw [hdec]
    have ht1 : |g s * (psi1 R (st.u1 x s) - psi1 R ((seq n).u1 x s)) * st.u2 x s| < ε / 2 := by
      rw [abs_mul, abs_mul]
      have ha : |g s| * |psi1 R (st.u1 x s) - psi1 R ((seq n).u1 x s)| ≤ C * |st.u1 x s - (seq n).u1 x s| := by
        calc |g s| * |psi1 R _ - psi1 R _| ≤ 1 * (C * |st.u1 x s - (seq n).u1 x s|) :=
              mul_le_mul (hg_abs s hs) (hpsi1_lip _ _) (abs_nonneg _) zero_le_one
          _ = C * |st.u1 x s - (seq n).u1 x s| := one_mul _
      calc |g s| * |psi1 R _ - psi1 R _| * |st.u2 x s|
          ≤ C * |st.u1 x s - (seq n).u1 x s| * B2_st := mul_le_mul ha (hB2_st x s hs) (abs_nonneg _) (by positivity)
        _ ≤ C * (B2_st + 1) * |st.u1 x s - (seq n).u1 x s| := by nlinarith [abs_nonneg (st.u1 x s - (seq n).u1 x s)]
        _ < C * (B2_st + 1) * (ε / (2 * K_f1)) := by gcongr
        _ = ε / 2 := by simp only [K_f1]; field_simp [(by positivity : C * (B2_st + 1) ≠ 0)]
    have ht2 : |g s * psi1 R ((seq n).u1 x s) * (st.u2 x s - (seq n).u2 x s)| < ε / 2 := by
      rw [abs_mul, abs_mul]
      have ha : |g s| * |psi1 R ((seq n).u1 x s)| ≤ C := by
        calc |g s| * |psi1 R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi1 _) (abs_nonneg _) zero_le_one
          _ = C := one_mul _
      calc |g s| * |psi1 R _| * |st.u2 x s - (seq n).u2 x s|
          ≤ C * |st.u2 x s - (seq n).u2 x s| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
        _ < C * (ε / (2 * C)) := by gcongr
        _ = ε / 2 := by field_simp [hC_pos.ne']
    linarith [abs_add_le (g s * (psi1 R (st.u1 x s) - psi1 R ((seq n).u1 x s)) * st.u2 x s)
        (g s * psi1 R ((seq n).u1 x s) * (st.u2 x s - (seq n).u2 x s))]
  have hf2_unif : TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => g p.2 * (psi2 R ((seq n).u1 p.1 p.2) * ((seq n).u2 p.1 p.2) ^ 2 +
        psi1 R ((seq n).u1 p.1 p.2) * (seq n).u3 p.1 p.2))
      (fun p => g p.2 * (psi2 R (st.u1 p.1 p.2) * (st.u2 p.1 p.2) ^ 2 +
        psi1 R (st.u1 p.1 p.2) * st.u3 p.1 p.2)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hU1_unif hU2_unif hU3_unif ⊢
    intro ε hε
    let K_1 := C * (B2_st ^ 2 + B3_st + 1)
    let K_2 := C * (B2_st + B2 + 1)
    filter_upwards [hU1_unif (ε / (3 * K_1)) (by positivity), hU2_unif (ε / (3 * K_2)) (by positivity),
      hU3_unif (ε / (3 * C)) (by positivity)] with n hn1 hn2 hn3 ⟨x, s⟩ ⟨_, hs⟩
    have h1 := hn1 (x, s) ⟨trivial, hs⟩
    have h2 := hn2 (x, s) ⟨trivial, hs⟩
    have h3 := hn3 (x, s) ⟨trivial, hs⟩
    rw [Real.dist_eq] at h1 h2 h3 ⊢
    rw [← mul_sub, abs_mul]
    set a1 := st.u1 x s; set b1 := (seq n).u1 x s
    set a2 := st.u2 x s; set b2 := (seq n).u2 x s
    set a3 := st.u3 x s; set b3 := (seq n).u3 x s
    have hdec : (psi2 R a1 * a2 ^ 2 + psi1 R a1 * a3) - (psi2 R b1 * b2 ^ 2 + psi1 R b1 * b3) =
        ((psi2 R a1 - psi2 R b1) * a2 ^ 2 + (psi1 R a1 - psi1 R b1) * a3) +
        psi2 R b1 * ((a2 + b2) * (a2 - b2)) + psi1 R b1 * (a3 - b3) := by ring
    rw [hdec]
    have ha2_sq : a2 ^ 2 ≤ B2_st ^ 2 := by nlinarith [abs_le.mp (hB2_st x s hs)]
    have ht1 : |(psi2 R a1 - psi2 R b1) * a2 ^ 2 + (psi1 R a1 - psi1 R b1) * a3| < ε / 3 := by
      have p1 : |(psi2 R a1 - psi2 R b1) * a2 ^ 2| ≤ C * |a1 - b1| * B2_st ^ 2 := by
        rw [abs_mul, abs_pow, sq_abs]
        exact mul_le_mul (hpsi2_lip a1 b1) ha2_sq (sq_nonneg _) (by positivity)
      have p2 : |(psi1 R a1 - psi1 R b1) * a3| ≤ C * |a1 - b1| * B3_st := by
        rw [abs_mul]; exact mul_le_mul (hpsi1_lip a1 b1) (hB3_st x s hs) (abs_nonneg _) (by positivity)
      calc |_| ≤ |(psi2 R a1 - psi2 R b1) * a2 ^ 2| + |(psi1 R a1 - psi1 R b1) * a3| := abs_add_le _ _
        _ ≤ C * |a1 - b1| * B2_st ^ 2 + C * |a1 - b1| * B3_st := add_le_add p1 p2
        _ ≤ K_1 * |a1 - b1| := by simp only [K_1]; nlinarith [abs_nonneg (a1 - b1)]
        _ < K_1 * (ε / (3 * K_1)) := by gcongr
        _ = ε / 3 := by field_simp [(by positivity : K_1 ≠ 0)]
    have ht2 : |psi2 R b1 * ((a2 + b2) * (a2 - b2))| < ε / 3 := by
      rw [abs_mul, abs_mul]
      have hsum : |a2 + b2| ≤ B2_st + B2 :=
        le_trans (abs_add_le a2 b2) (add_le_add (hB2_st x s hs) (hu2_unif n x s hs))
      calc |psi2 R b1| * (|a2 + b2| * |a2 - b2|)
          ≤ C * ((B2_st + B2) * |a2 - b2|) := mul_le_mul (hpsi2 b1)
            (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)) (by positivity) hC_pos.le
        _ ≤ K_2 * |a2 - b2| := by simp only [K_2]; nlinarith [abs_nonneg (a2 - b2)]
        _ < K_2 * (ε / (3 * K_2)) := by gcongr
        _ = ε / 3 := by field_simp [(by positivity : K_2 ≠ 0)]
    have ht3 : |psi1 R b1 * (a3 - b3)| < ε / 3 := by
      rw [abs_mul]
      calc |psi1 R b1| * |a3 - b3| ≤ C * |a3 - b3| := mul_le_mul_of_nonneg_right (hpsi1 b1) (abs_nonneg _)
        _ < C * (ε / (3 * C)) := by gcongr
        _ = ε / 3 := by field_simp [hC_pos.ne']
    have hsum_all : |((psi2 R a1 - psi2 R b1) * a2 ^ 2 + (psi1 R a1 - psi1 R b1) * a3) +
        psi2 R b1 * ((a2 + b2) * (a2 - b2)) + psi1 R b1 * (a3 - b3)| < ε := by
      have t1 := abs_add_le (((psi2 R a1 - psi2 R b1) * a2 ^ 2 + (psi1 R a1 - psi1 R b1) * a3) +
        psi2 R b1 * ((a2 + b2) * (a2 - b2))) (psi1 R b1 * (a3 - b3))
      have t2 := abs_add_le ((psi2 R a1 - psi2 R b1) * a2 ^ 2 + (psi1 R a1 - psi1 R b1) * a3)
        (psi2 R b1 * ((a2 + b2) * (a2 - b2)))
      linarith
    calc |g s| * |_| ≤ 1 * |_| := mul_le_mul_of_nonneg_right (hg_abs s hs) (abs_nonneg _)
      _ = |_| := one_mul _
      _ < ε := hsum_all
  -- Conclude the fixed point equations
  have heq_u : ∀ x, ∀ t ∈ Icc (0 : ℝ) T,
      st.u x t = heat u₀ x t + duhamel (fun y s => g s * psi R (st.u1 y s)) x t := fun x t ht => by
    have hL1 := hU_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩
    have hR1 := tendsto_const_nhds (x := heat u₀ x t) |>.add (hduhamel_lim
      (fun n y s => g s * psi R ((seq n).u1 y s)) (fun y s => g s * psi R (st.u1 y s))
      (fun n => hg_cT.mul (hpsi_c.comp_continuousOn (hgood n).cont1))
      (fun n s hs => periodic_comp ((hgood n).per1 s hs) (fun z => g s * psi R z))
      (hg_cT.mul (hpsi_c.comp_continuousOn hst_cont1))
      (fun s hs => periodic_comp (hst_per1 s hs) (fun z => g s * psi R z))
      hf0_unif x t ht)
    exact tendsto_nhds_unique hL1 hR1
  have heq_u1X : ∀ x, ∀ t ∈ Icc (0 : ℝ) T,
      st.u1 x t = heat u₀1 x t + duhamelX (fun y s => g s * psi R (st.u1 y s)) x t := fun x t ht => by
    have hL1 := (hU1_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩).comp (tendsto_add_atTop_nat 1)
    have hR1 := tendsto_const_nhds (x := heat u₀1 x t) |>.add (hduhamelX_lim
      (fun n y s => g s * psi R ((seq n).u1 y s)) (fun y s => g s * psi R (st.u1 y s))
      (fun n => hg_cT.mul (hpsi_c.comp_continuousOn (hgood n).cont1))
      (fun n s hs => periodic_comp ((hgood n).per1 s hs) (fun z => g s * psi R z))
      (hg_cT.mul (hpsi_c.comp_continuousOn hst_cont1))
      (fun s hs => periodic_comp (hst_per1 s hs) (fun z => g s * psi R z))
      hf0_unif x t ht)
    exact tendsto_nhds_unique hL1 hR1
  have heq_u1 : ∀ x, ∀ t ∈ Icc (0 : ℝ) T,
      st.u1 x t = heat u₀1 x t + duhamel (fun y s => g s * psi1 R (st.u1 y s) * st.u2 y s) x t := fun x t ht => by
    rw [heq_u1X x t ht]
    congr 1
    have hf0c : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi R (st.u1 p.1 p.2)) S :=
      hg_cT.mul (hpsi_c.comp_continuousOn hst_cont1)
    have hf1c : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi1 R (st.u1 p.1 p.2) * st.u2 p.1 p.2) S :=
      (hg_cT.mul (hpsi1_c.comp_continuousOn hst_cont1)).mul hst_cont2
    have hf0b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi R (st.u1 y s)| ≤ C := fun y s hs => by
      rw [abs_mul]; calc |g s| * |psi R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi0 _) (abs_nonneg _) zero_le_one
        _ = C := one_mul _
    have hf1b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi1 R (st.u1 y s) * st.u2 y s| ≤ C * B2_st := fun y s hs => by
      rw [abs_mul, abs_mul]
      have h1 : |g s| * |psi1 R (st.u1 y s)| ≤ C := by
        calc |g s| * |psi1 R (st.u1 y s)| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi1 _) (abs_nonneg _) zero_le_one
          _ = C := one_mul _
      exact mul_le_mul h1 (hB2_st y s hs) (abs_nonneg _) hC_pos.le
    have hf0d : ∀ y, ∀ s ∈ Icc (0 : ℝ) T,
        HasDerivAt (fun z => g s * psi R (st.u1 z s)) (g s * psi1 R (st.u1 y s) * st.u2 y s) y := fun y s hs => by
      have h1 := ((hasDerivAt_psi hR (st.u1 y s)).comp y (hst_hd2 s hs y)).const_mul (g s)
      exact h1.congr_deriv (by ring)
    exact duhamelX_eq_duhamel_deriv hT.le hf0c hf0b hf0d hf1c hf1b ht x
  have heq_u2X : ∀ x, ∀ t ∈ Icc (0 : ℝ) T,
      st.u2 x t = heat u₀2 x t + duhamelX (fun y s => g s * psi1 R (st.u1 y s) * st.u2 y s) x t := fun x t ht => by
    have hL1 := (hU2_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩).comp (tendsto_add_atTop_nat 1)
    have hR1 := tendsto_const_nhds (x := heat u₀2 x t) |>.add (hduhamelX_lim
      (fun n y s => g s * psi1 R ((seq n).u1 y s) * (seq n).u2 y s)
      (fun y s => g s * psi1 R (st.u1 y s) * st.u2 y s)
      (fun n => (hg_cT.mul (hpsi1_c.comp_continuousOn (hgood n).cont1)).mul (hgood n).cont2)
      (fun n s hs => periodic_comp2 ((hgood n).per1 s hs) ((hgood n).per2 s hs) (fun a b => g s * psi1 R a * b))
      ((hg_cT.mul (hpsi1_c.comp_continuousOn hst_cont1)).mul hst_cont2)
      (fun s hs => periodic_comp2 (hst_per1 s hs) (hst_per2 s hs) (fun a b => g s * psi1 R a * b))
      hf1_unif x t ht)
    exact tendsto_nhds_unique hL1 hR1
  have heq_u3X : ∀ x, ∀ t ∈ Icc (0 : ℝ) T,
      st.u3 x t = heat u₀3 x t + duhamelX (fun y s => g s * (psi2 R (st.u1 y s) * (st.u2 y s) ^ 2 +
        psi1 R (st.u1 y s) * st.u3 y s)) x t := fun x t ht => by
    have hL1 := (hU3_unif.tendsto_at (x := (x, t)) ⟨trivial, ht⟩).comp (tendsto_add_atTop_nat 1)
    have hR1 := tendsto_const_nhds (x := heat u₀3 x t) |>.add (hduhamelX_lim
      (fun n y s => g s * (psi2 R ((seq n).u1 y s) * ((seq n).u2 y s) ^ 2 + psi1 R ((seq n).u1 y s) * (seq n).u3 y s))
      (fun y s => g s * (psi2 R (st.u1 y s) * (st.u2 y s) ^ 2 + psi1 R (st.u1 y s) * st.u3 y s))
      (fun n => hg_cT.mul (((hpsi2_c.comp_continuousOn (hgood n).cont1).mul ((hgood n).cont2.pow 2)).add
        ((hpsi1_c.comp_continuousOn (hgood n).cont1).mul (hgood n).cont3)))
      (fun n s hs => periodic_comp3 ((hgood n).per1 s hs) ((hgood n).per2 s hs) ((hgood n).per3 s hs)
        (fun a b c => g s * (psi2 R a * b ^ 2 + psi1 R a * c)))
      (hg_cT.mul (((hpsi2_c.comp_continuousOn hst_cont1).mul (hst_cont2.pow 2)).add
        ((hpsi1_c.comp_continuousOn hst_cont1).mul hst_cont3)))
      (fun s hs => periodic_comp3 (hst_per1 s hs) (hst_per2 s hs) (hst_per3 s hs)
        (fun a b c => g s * (psi2 R a * b ^ 2 + psi1 R a * c)))
      hf2_unif x t ht)
    exact tendsto_nhds_unique hL1 hR1
  refine ⟨st, hst_good, ?_, ?_, heq_u, heq_u1X, heq_u1, heq_u2X, heq_u3X⟩
  · intro x; rw [heq_u x 0 (left_mem_Icc.mpr hT.le)]; simp [heat, duhamel]
  · intro x; rw [heq_u1X x 0 (left_mem_Icc.mpr hT.le)]; first | (simp [heat, duhamelX]; rfl) | simp [heat, duhamelX, u₀1] | simp [heat, duhamelX]

-- Section 6: Maximum principle, uniqueness, and global gluing

set_option maxHeartbeats 1600000 in
/-- Uniqueness of truncated Duhamel solutions on `[0, T]`. -/
lemma truncated_solution_unique {L T R : ℝ} (hL : 0 < L) (hT : 0 < T) (hR : 0 < R)
    {g u₀ : ℝ → ℝ} (hg_c : ContinuousOn g (Ici 0)) (hg_b : ∀ t, 0 ≤ t → 0 < g t ∧ g t < 1)
    {st1 st2 : PicardState}
    (hg1 : GoodState (2 * L) T st1) (hg2 : GoodState (2 * L) T st2)
    (hu1 : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, st1.u x t = heat u₀ x t + duhamel (fun y s => g s * psi R (st1.u1 y s)) x t)
    (hu2 : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, st2.u x t = heat u₀ x t + duhamel (fun y s => g s * psi R (st2.u1 y s)) x t)
    (hu1X : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, st1.u1 x t = heat (deriv u₀) x t + duhamelX (fun y s => g s * psi R (st1.u1 y s)) x t)
    (hu2X : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, st2.u1 x t = heat (deriv u₀) x t + duhamelX (fun y s => g s * psi R (st2.u1 y s)) x t) :
    ∀ x, ∀ t ∈ Icc (0 : ℝ) T, st1.u x t = st2.u x t := by
  have hP : 0 < 2 * L := by linarith
  obtain ⟨C, hC_pos, hpsi0, hpsi1, _, _⟩ := psi_bounds hR
  have hpsi_lip : ∀ a b, |psi R a - psi R b| ≤ C * |a - b| :=
    lipschitz_of_hasDerivAt_bound hC_pos.le (hasDerivAt_psi hR) hpsi1
  have hg_abs : ∀ s ∈ Icc (0 : ℝ) T, |g s| ≤ 1 := fun s hs => by
    have ⟨h1, h2⟩ := hg_b s hs.1; rw [abs_of_pos h1]; exact h2.le
  let lam : ℝ := (6 * C) ^ 2 + 1
  have hlam : 0 < lam := by positivity
  have hcontr : 3 * C / Real.sqrt lam ≤ 1 / 2 := by
    have hsq : 6 * C ≤ Real.sqrt lam := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * C)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hlam)]; linarith
  -- Weighted sup of |st1.u1 - st2.u1| on [0, 2*L] × [0, T]
  let w : ℝ × ℝ → ℝ := fun p => Real.exp (-lam * p.2) * |st1.u1 p.1 p.2 - st2.u1 p.1 p.2|
  have hw_cont : ContinuousOn w (univ ×ˢ Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul (hg1.cont1.sub hg2.cont1).abs
  have hcomp : IsCompact (Icc (0 : ℝ) (2 * L) ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) (2 * L) ×ˢ Icc (0 : ℝ) T).Nonempty := ⟨(0, 0), ⟨left_mem_Icc.mpr hP.le, left_mem_Icc.mpr hT.le⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hcomp.exists_isMaxOn hne
    (hw_cont.mono (Set.prod_mono (subset_univ _) Subset.rfl))
  let D := w p₀
  have hD0 : 0 ≤ D := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hD_le : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, |st1.u1 x t - st2.u1 x t| ≤ D * Real.exp (lam * t) := fun x t ht => by
    let k : ℤ := ⌊x / (2 * L)⌋
    have h1 : 0 ≤ x - (k : ℝ) * (2 * L) := by
      have := (le_div_iff₀ hP).mp (Int.floor_le (x / (2 * L))); linarith
    have h2 : x - (k : ℝ) * (2 * L) ≤ 2 * L := by
      have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / (2 * L))); linarith
    have heq1 : st1.u1 (x - (k : ℝ) * (2 * L)) t = st1.u1 x t := by
      simpa [sub_eq_add_neg] using periodic_zsmul (hg1.per1 t ht) (-k) x
    have heq2 : st2.u1 (x - (k : ℝ) * (2 * L)) t = st2.u1 x t := by
      simpa [sub_eq_add_neg] using periodic_zsmul (hg2.per1 t ht) (-k) x
    have hmax_pt : w (x - (k : ℝ) * (2 * L), t) ≤ D := hp₀_max ⟨⟨h1, h2⟩, ht⟩
    simp only [w, heq1, heq2] at hmax_pt
    calc |st1.u1 x t - st2.u1 x t|
        = Real.exp (lam * t) * (Real.exp (-lam * t) * |st1.u1 x t - st2.u1 x t|) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (lam * t) * D := by gcongr
      _ = D * Real.exp (lam * t) := mul_comm _ _
  -- Show D ≤ (1/2) * D
  have hD_half : D ≤ (1 / 2 : ℝ) * D := by
    let x := p₀.1
    let t := p₀.2
    have ht : t ∈ Icc (0 : ℝ) T := hp₀_mem.2
    have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
      hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
    have hpsi_c : Continuous (psi R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi hR z).continuousAt
    let diff_f : ℝ → ℝ → ℝ := fun y s => g s * psi R (st1.u1 y s) - g s * psi R (st2.u1 y s)
    have hfa : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi R (st1.u1 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
      hg_cT.mul (hpsi_c.comp_continuousOn hg1.cont1)
    have hfb : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi R (st2.u1 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
      hg_cT.mul (hpsi_c.comp_continuousOn hg2.cont1)
    have hba : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi R (st1.u1 y s)| ≤ C := fun y s hs => by
      rw [abs_mul]; calc |g s| * |psi R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi0 _) (abs_nonneg _) zero_le_one
        _ = C := one_mul _
    have hbb : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi R (st2.u1 y s)| ≤ C := fun y s hs => by
      rw [abs_mul]; calc |g s| * |psi R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi0 _) (abs_nonneg _) zero_le_one
        _ = C := one_mul _
    have hdiff_eq : st1.u1 x t - st2.u1 x t = duhamelX diff_f x t := by
      rw [hu1X x t ht, hu2X x t ht, add_sub_add_left_eq_sub]
      unfold duhamelX
      rw [← intervalIntegral.integral_sub (intervalIntegrable_heatX hT.le hfa hba ht)
        (intervalIntegrable_heatX hT.le hfb hbb ht)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hst hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
      unfold heatX; rw [if_pos hts, if_pos hts, if_pos hts]
      have hc1 : Continuous (fun y => g s * psi R (st1.u1 y s)) :=
        hfa.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
      have hc2 : Continuous (fun y => g s * psi R (st2.u1 y s)) :=
        hfb.comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
      rw [← integral_sub (integrable_Kx_mul hts hc1 (fun y => hba y s hsIcc) x)
        (integrable_Kx_mul hts hc2 (fun y => hbb y s hsIcc) x)]
      congr 1; ext y; simp only [diff_f]; ring
    have hdiff_b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |diff_f y s| ≤ (C * D) * Real.exp (lam * s) := fun y s hs => by
      simp only [diff_f]; rw [← mul_sub, abs_mul]
      calc |g s| * |psi R (st1.u1 y s) - psi R (st2.u1 y s)|
          ≤ 1 * (C * |st1.u1 y s - st2.u1 y s|) :=
            mul_le_mul (hg_abs s hs) (hpsi_lip _ _) (abs_nonneg _) zero_le_one
        _ = C * |st1.u1 y s - st2.u1 y s| := one_mul _
        _ ≤ C * (D * Real.exp (lam * s)) := by gcongr; exact hD_le y s hs
        _ = (C * D) * Real.exp (lam * s) := by ring
    have hdiff_bM : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |diff_f y s| ≤ (C * D) * Real.exp (lam * T) := fun y s hs => by
      calc |diff_f y s| ≤ (C * D) * Real.exp (lam * s) := hdiff_b y s hs
        _ ≤ (C * D) * Real.exp (lam * T) := by gcongr; exact hs.2
    have hle1 : |st1.u1 x t - st2.u1 x t| ≤ (1 / 2 : ℝ) * D * Real.exp (lam * t) := by
      rw [hdiff_eq]; unfold duhamelX
      calc |∫ s in (0 : ℝ)..t, heatX (fun y => diff_f y s) x (t - s)|
          ≤ ∫ s in (0 : ℝ)..t, |heatX (fun y => diff_f y s) x (t - s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, (C * D) * ((1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s)) := by
            refine intervalIntegral.integral_mono_ae_restrict ht.1
              (intervalIntegrable_heatX hT.le (hfa.sub hfb) hdiff_bM ht).abs
              (((intervalIntegrable_inv_sqrt_sub ht.1).mul_continuousOn (by fun_prop)).const_mul (C * D)) ?_
            have hne : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
            rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
            filter_upwards [hne] with s hst ⟨hs0, hsle⟩
            have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hsle hst)
            have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0, le_trans hsle ht.2⟩
            have hcs : Continuous (fun y => diff_f y s) :=
              (hfa.sub hfb).comp_continuous (Continuous.prodMk_left s) (fun y => ⟨trivial, hsIcc⟩)
            have hb1 := heatX_bound hts hcs (fun y => hdiff_b y s hsIcc) x
            linarith [show C * D * Real.exp (lam * s) / Real.sqrt (Real.pi * (t - s)) =
                C * D * ((1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s)) by ring]
        _ = (C * D) * ∫ s in (0 : ℝ)..t, (1 / Real.sqrt (Real.pi * (t - s))) * Real.exp (lam * s) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (C * D) * ((3 / Real.sqrt lam) * Real.exp (lam * t)) := by
            gcongr; exact intervalIntegral_inv_sqrt_exp_le hlam ht.1
        _ = (3 * C / Real.sqrt lam) * D * Real.exp (lam * t) := by ring
        _ ≤ (1 / 2 : ℝ) * D * Real.exp (lam * t) := by gcongr
    calc D = Real.exp (-lam * t) * |st1.u1 x t - st2.u1 x t| := rfl
      _ ≤ Real.exp (-lam * t) * ((1 / 2 : ℝ) * D * Real.exp (lam * t)) := by gcongr
      _ = (1 / 2 : ℝ) * D := by
          have : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
          nlinarith
  have hD_zero : D = 0 := by linarith
  have hu1_eq : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, st1.u1 x t = st2.u1 x t := fun x t ht => by
    have h := hD_le x t ht
    rw [hD_zero, zero_mul] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  intro x t ht
  rw [hu1 x t ht, hu2 x t ht]
  congr 1
  unfold duhamel
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht.1] at hs
  have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
  have hfeq : (fun y => g s * psi R (st1.u1 y s)) = fun y => g s * psi R (st2.u1 y s) :=
    funext fun y => by rw [hu1_eq y s hsIcc]
  rw [hfeq]

set_option maxHeartbeats 1600000 in
lemma exists_classical_solution_with_R {L T R M1 : ℝ} (hL : 0 < L) (hT : 0 < T) (hR : M1 < R) (hM1_0 : 0 ≤ M1)
    {g : ℝ → ℝ} (hg_c : ContinuousOn g (Ici 0)) (hg_b : ∀ t, 0 ≤ t → 0 < g t ∧ g t < 1)
    {u₀ : ℝ → ℝ} (hu₀_s : ContDiff ℝ (⊤ : ℕ∞) u₀) (hu₀_p : Function.Periodic u₀ (2 * L))
    (hM1 : ∀ x, |deriv u₀ x| ≤ M1) :
    ∃ st : PicardState,
      GoodState (2 * L) T st ∧
      (∀ x, st.u x 0 = u₀ x) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) T,
        st.u x t = heat u₀ x t + duhamel (fun y s => g s * psi R (st.u1 y s)) x t) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) T,
        st.u1 x t = heat (deriv u₀) x t + duhamelX (fun y s => g s * psi R (st.u1 y s)) x t) ∧
      (∀ x, ∀ t ∈ Ioo (0 : ℝ) T,
        HasDerivAt (fun s => st.u x s) (st.u2 x t + g t * (st.u1 x t) ^ 2) t) := by
  have hP : 0 < 2 * L := by linarith
  have hRpos : 0 < R := by linarith
  obtain ⟨st, hgood, hu0, hu10, heq_u, heq_u1X, heq_u1, heq_u2X, heq_u3X⟩ :=
    exists_truncated_solution hL hT hg_c hg_b hu₀_s hu₀_p hRpos
  let u₀1 := deriv u₀
  let u₀2 := deriv u₀1
  have hu₀_c : Continuous u₀ := hu₀_s.continuous
  have hu₀1_s : ContDiff ℝ (⊤ : ℕ∞) u₀1 := hu₀_s.deriv'
  have hu₀2_s : ContDiff ℝ (⊤ : ℕ∞) u₀2 := hu₀1_s.deriv'
  have hu₀1_c : Continuous u₀1 := hu₀1_s.continuous
  have hu₀2_c : Continuous u₀2 := hu₀2_s.continuous
  have hu₀1_p : Function.Periodic u₀1 (2 * L) := periodic_deriv hu₀_p
  have hu₀2_p : Function.Periodic u₀2 (2 * L) := periodic_deriv hu₀1_p
  have hu₀_d1 : ∀ x, HasDerivAt u₀ (u₀1 x) x := fun x => (hu₀_s.differentiable (by simp) x).hasDerivAt
  have hu₀_d2 : ∀ x, HasDerivAt u₀1 (u₀2 x) x := fun x => (hu₀1_s.differentiable (by simp) x).hasDerivAt
  obtain ⟨M0, _, hM0⟩ := periodic_exists_bound hP hu₀_c hu₀_p
  obtain ⟨M2, _, hM2⟩ := periodic_exists_bound hP hu₀2_c hu₀2_p
  obtain ⟨C, hC_pos, hpsi0, hpsi1, hpsi2, _⟩ := psi_bounds hRpos
  have hg_cT : ContinuousOn (fun p : ℝ × ℝ => g p.2) (univ ×ˢ Icc 0 T) :=
    hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1)
  have hpsi_c : Continuous (psi R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi hRpos z).continuousAt
  have hpsi1_c : Continuous (psi1 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi1 hRpos z).continuousAt
  have hpsi2_c : Continuous (psi2 R) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_psi2 hRpos z).continuousAt
  have hg_abs : ∀ s ∈ Icc (0 : ℝ) T, |g s| ≤ 1 := fun s hs => by
    have ⟨h1, h2⟩ := hg_b s hs.1; rw [abs_of_pos h1]; exact h2.le
  obtain ⟨B2, _, hB2⟩ := periodic_param_exists_bound hP hT.le hgood.cont2 hgood.per2
  obtain ⟨B3, _, hB3⟩ := periodic_param_exists_bound hP hT.le hgood.cont3 hgood.per3
  -- Time derivative of st.u on Ioo 0 T
  have hu_t : ∀ x, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s => st.u x s) (st.u2 x t + g t * psi R (st.u1 x t)) t := fun x t ht => by
    have hf0c : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi R (st.u1 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
      hg_cT.mul (hpsi_c.comp_continuousOn hgood.cont1)
    have hf0p : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => g s * psi R (st.u1 y s)) (2 * L) :=
      fun s hs y => by
        have h := hgood.per1 s hs y; dsimp only at h ⊢; rw [h]
    have hf0b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi R (st.u1 y s)| ≤ C := fun y s hs => by
      rw [abs_mul]; calc |g s| * |psi R _| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi0 _) (abs_nonneg _) zero_le_one
        _ = C := one_mul _
    have hf1c : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi1 R (st.u1 p.1 p.2) * st.u2 p.1 p.2) (univ ×ˢ Icc 0 T) :=
      (hg_cT.mul (hpsi1_c.comp_continuousOn hgood.cont1)).mul hgood.cont2
    have hf1b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi1 R (st.u1 y s) * st.u2 y s| ≤ C * B2 := fun y s hs => by
      rw [abs_mul, abs_mul]
      have h1 : |g s| * |psi1 R (st.u1 y s)| ≤ C := by
        calc |g s| * |psi1 R (st.u1 y s)| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi1 _) (abs_nonneg _) zero_le_one
          _ = C := one_mul _
      exact mul_le_mul h1 (hB2 y s hs) (abs_nonneg _) hC_pos.le
    have hf0d : ∀ y, ∀ s ∈ Icc (0 : ℝ) T,
        HasDerivAt (fun z => g s * psi R (st.u1 z s)) (g s * psi1 R (st.u1 y s) * st.u2 y s) y := fun y s hs => by
      have h1 := ((hasDerivAt_psi hRpos (st.u1 y s)).comp y (hgood.hd2 s hs y)).const_mul (g s)
      exact h1.congr_deriv (by ring)
    have hheat_t := hasDerivAt_heat_t ht.1 hu₀_c hM0 hu₀_d1 hu₀1_c hM1 x
    have hheat_eq : heatX u₀1 x t = heat u₀2 x t :=
      heatX_eq_heat_deriv ht.1 hu₀1_c hM1 hu₀_d2 hu₀2_c hM2 x
    rw [hheat_eq] at hheat_t
    have hduh_t := hasDerivAt_duhamel_t hP hT.le hf0c hf0p hf0b hf0d hf1c hf1b ht x
    have hsum := hheat_t.add hduh_t
    have hev : (fun s => st.u x s) =ᶠ[𝓝 t]
        fun s => heat u₀ x s + duhamel (fun y r => g r * psi R (st.u1 y r)) x s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact heq_u x s ⟨hs.1.le, hs.2.le⟩
    have hval : heat u₀2 x t + (g t * psi R (st.u1 x t) + duhamelX (fun y s => g s * psi1 R (st.u1 y s) * st.u2 y s) x t) =
        st.u2 x t + g t * psi R (st.u1 x t) := by
      rw [heq_u2X x t ⟨ht.1.le, ht.2.le⟩]; ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq hev
  -- Time derivative of st.u1 on Ioo 0 T
  have hu1_t : ∀ x, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s => st.u1 x s) (st.u3 x t + g t * psi1 R (st.u1 x t) * st.u2 x t) t := fun x t ht => by
    let u₀3 := deriv u₀2
    have hu₀3_s : ContDiff ℝ (⊤ : ℕ∞) u₀3 := hu₀2_s.deriv'
    have hu₀3_c : Continuous u₀3 := hu₀3_s.continuous
    have hu₀3_p : Function.Periodic u₀3 (2 * L) := periodic_deriv hu₀2_p
    have hu₀_d3 : ∀ x, HasDerivAt u₀2 (u₀3 x) x := fun x => (hu₀2_s.differentiable (by simp) x).hasDerivAt
    obtain ⟨M3, _, hM3⟩ := periodic_exists_bound hP hu₀3_c hu₀3_p
    have hf1c : ContinuousOn (fun p : ℝ × ℝ => g p.2 * psi1 R (st.u1 p.1 p.2) * st.u2 p.1 p.2) (univ ×ˢ Icc 0 T) :=
      (hg_cT.mul (hpsi1_c.comp_continuousOn hgood.cont1)).mul hgood.cont2
    have hf1p : ∀ s ∈ Icc (0 : ℝ) T, Function.Periodic (fun y => g s * psi1 R (st.u1 y s) * st.u2 y s) (2 * L) :=
      fun s hs y => by
        have h1 := hgood.per1 s hs y; have h2 := hgood.per2 s hs y; dsimp only at h1 h2 ⊢; rw [h1, h2]
    have hf1b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * psi1 R (st.u1 y s) * st.u2 y s| ≤ C * B2 := fun y s hs => by
      rw [abs_mul, abs_mul]
      have h1 : |g s| * |psi1 R (st.u1 y s)| ≤ C := by
        calc |g s| * |psi1 R (st.u1 y s)| ≤ 1 * C := mul_le_mul (hg_abs s hs) (hpsi1 _) (abs_nonneg _) zero_le_one
          _ = C := one_mul _
      exact mul_le_mul h1 (hB2 y s hs) (abs_nonneg _) hC_pos.le
    have hf2c : ContinuousOn (fun p : ℝ × ℝ => g p.2 * (psi2 R (st.u1 p.1 p.2) * (st.u2 p.1 p.2) ^ 2 +
        psi1 R (st.u1 p.1 p.2) * st.u3 p.1 p.2)) (univ ×ˢ Icc 0 T) :=
      hg_cT.mul (((hpsi2_c.comp_continuousOn hgood.cont1).mul (hgood.cont2.pow 2)).add
        ((hpsi1_c.comp_continuousOn hgood.cont1).mul hgood.cont3))
    have hf2b : ∀ y, ∀ s ∈ Icc (0 : ℝ) T, |g s * (psi2 R (st.u1 y s) * (st.u2 y s) ^ 2 +
        psi1 R (st.u1 y s) * st.u3 y s)| ≤ C * B2 ^ 2 + C * B3 := fun y s hs => by
      rw [abs_mul]
      have hsq : (st.u2 y s) ^ 2 ≤ B2 ^ 2 := by nlinarith [abs_le.mp (hB2 y s hs)]
      have h1 : |psi2 R (st.u1 y s) * (st.u2 y s) ^ 2| ≤ C * B2 ^ 2 := by
        rw [abs_mul, abs_pow, sq_abs]; exact mul_le_mul (hpsi2 _) hsq (sq_nonneg _) hC_pos.le
      have h2 : |psi1 R (st.u1 y s) * st.u3 y s| ≤ C * B3 := by
        rw [abs_mul]; exact mul_le_mul (hpsi1 _) (hB3 y s hs) (abs_nonneg _) hC_pos.le
      have h3 := le_trans (abs_add_le _ _) (add_le_add h1 h2)
      calc |g s| * |_| ≤ 1 * (C * B2 ^ 2 + C * B3) := mul_le_mul (hg_abs s hs) h3 (abs_nonneg _) zero_le_one
        _ = C * B2 ^ 2 + C * B3 := one_mul _
    have hf1d : ∀ y, ∀ s ∈ Icc (0 : ℝ) T,
        HasDerivAt (fun z => g s * psi1 R (st.u1 z s) * st.u2 z s)
          (g s * (psi2 R (st.u1 y s) * (st.u2 y s) ^ 2 + psi1 R (st.u1 y s) * st.u3 y s)) y := fun y s hs => by
      have h1 := (((hasDerivAt_psi1 hRpos (st.u1 y s)).comp y (hgood.hd2 s hs y)).const_mul (g s)).mul (hgood.hd3 s hs y)
      exact h1.congr_deriv (by simp only [Function.comp_apply]; ring)
    have hheat_t := hasDerivAt_heat_t ht.1 hu₀1_c hM1 hu₀_d2 hu₀2_c hM2 x
    have hheat_eq : heatX u₀2 x t = heat u₀3 x t :=
      heatX_eq_heat_deriv ht.1 hu₀2_c hM2 hu₀_d3 hu₀3_c hM3 x
    rw [hheat_eq] at hheat_t
    have hduh_t := hasDerivAt_duhamel_t hP hT.le hf1c hf1p hf1b hf1d hf2c hf2b ht x
    have hsum := hheat_t.add hduh_t
    have hev : (fun s => st.u1 x s) =ᶠ[𝓝 t]
        fun s => heat u₀1 x s + duhamel (fun y r => g r * psi1 R (st.u1 y r) * st.u2 y r) x s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact heq_u1 x s ⟨hs.1.le, hs.2.le⟩
    have hval : heat u₀3 x t + (g t * psi1 R (st.u1 x t) * st.u2 x t +
        duhamelX (fun y s => g s * (psi2 R (st.u1 y s) * (st.u2 y s) ^ 2 + psi1 R (st.u1 y s) * st.u3 y s)) x t) =
        st.u3 x t + g t * psi1 R (st.u1 x t) * st.u2 x t := by
      rw [heq_u3X x t ⟨ht.1.le, ht.2.le⟩]; ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq hev
  -- Maximum principle on [0, T'] for any 0 < T' < T: |st.u1 x t| ≤ M1
  have hmax_princ : ∀ x, ∀ t ∈ Ioo (0 : ℝ) T, |st.u1 x t| ≤ M1 := by
    intro x t ht
    let T' := (t + T) / 2
    have hT'0 : 0 < T' := by dsimp only [T']; linarith [ht.1, ht.2]
    have hT'T : T' < T := by dsimp only [T']; linarith [ht.2]
    have htT' : t ∈ Icc (0 : ℝ) T' := ⟨ht.1.le, by dsimp only [T']; linarith [ht.2]⟩
    -- Upper bound: st.u1 x t ≤ M1
    have hup : st.u1 x t ≤ M1 := by
      by_contra hgt
      push_neg at hgt
      let ε := (st.u1 x t - M1) / (2 * T')
      have hε : 0 < ε := by positivity
      let w : ℝ × ℝ → ℝ := fun p => st.u1 p.1 p.2 - ε * p.2
      have hw_c : ContinuousOn w (Icc 0 (2 * L) ×ˢ Icc 0 T') :=
        (hgood.cont1.mono (Set.prod_mono (subset_univ _) (Icc_subset_Icc_right hT'T.le))).sub
          ((by fun_prop : Continuous fun p : ℝ × ℝ => ε * p.2).continuousOn)
      have hcomp : IsCompact (Icc (0 : ℝ) (2 * L) ×ˢ Icc (0 : ℝ) T') := isCompact_Icc.prod isCompact_Icc
      have hne : (Icc (0 : ℝ) (2 * L) ×ˢ Icc (0 : ℝ) T').Nonempty := ⟨(0, 0), ⟨left_mem_Icc.mpr hP.le, left_mem_Icc.mpr hT'0.le⟩⟩
      obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hmax⟩ := hcomp.exists_isMaxOn hne hw_c
      have hmax_all : ∀ y, ∀ s ∈ Icc (0 : ℝ) T', w (y, s) ≤ w (x₀, t₀) := fun y s hs => by
        let k : ℤ := ⌊y / (2 * L)⌋
        have h1 : 0 ≤ y - (k : ℝ) * (2 * L) := by
          have := (le_div_iff₀ hP).mp (Int.floor_le (y / (2 * L))); linarith
        have h2 : y - (k : ℝ) * (2 * L) ≤ 2 * L := by
          have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (y / (2 * L))); linarith
        have heq : st.u1 (y - (k : ℝ) * (2 * L)) s = st.u1 y s := by
          simpa [sub_eq_add_neg] using periodic_zsmul (hgood.per1 s ⟨hs.1, le_trans hs.2 hT'T.le⟩) (-k) y
        have := hmax (show ((y - (k : ℝ) * (2 * L), s) : ℝ × ℝ) ∈ Icc (0 : ℝ) (2 * L) ×ˢ Icc (0 : ℝ) T' from ⟨⟨h1, h2⟩, hs⟩)
        simpa [w, heq] using this
      rcases eq_or_lt_of_le ht₀.1 with h0 | ht₀pos
      · have h0' : t₀ = 0 := h0.symm
        subst h0'
        have hle := hmax_all x t htT'
        simp only [w, mul_zero, sub_zero] at hle
        rw [hu10 x₀] at hle
        have h1 : deriv u₀ x₀ ≤ M1 := (abs_le.mp (hM1 x₀)).2
        have h2 : ε * t ≤ ε * T' := by gcongr; exact htT'.2
        have h3 : ε * T' = (st.u1 x t - M1) / 2 := by simp only [ε]; field_simp [hT'0.ne']
        linarith
      · have ht₀_in : t₀ ∈ Ioo (0 : ℝ) T := ⟨ht₀pos, lt_of_le_of_lt ht₀.2 hT'T⟩
        have hx_max : IsLocalMax (fun y => st.u1 y t₀) x₀ := by
          rw [IsLocalMax, IsMaxFilter]
          refine Filter.Eventually.of_forall fun y => ?_
          have := hmax_all y t₀ ht₀
          simp only [w] at this; linarith
        have h_u2_0 : st.u2 x₀ t₀ = 0 := by
          rw [← (hgood.hd2 t₀ ⟨ht₀.1, le_trans ht₀.2 hT'T.le⟩ x₀).deriv]
          exact hx_max.deriv_eq_zero
        have h_u3_le : st.u3 x₀ t₀ ≤ 0 :=
          isLocalMax_deriv_deriv_nonpos (f := fun y => st.u1 y t₀) (f' := fun y => st.u2 y t₀)
            (f'' := fun y => st.u3 y t₀) (x₀ := x₀) hx_max (hgood.hd2 t₀ ⟨ht₀.1, le_trans ht₀.2 hT'T.le⟩)
            (hgood.hd3 t₀ ⟨ht₀.1, le_trans ht₀.2 hT'T.le⟩ x₀)
        have ht_deriv : HasDerivAt (fun s => w (x₀, s))
            (st.u3 x₀ t₀ + g t₀ * psi1 R (st.u1 x₀ t₀) * st.u2 x₀ t₀ - ε) t₀ := by
          have h1 := hu1_t x₀ t₀ ht₀_in
          have h2 : HasDerivAt (fun s => ε * s) ε t₀ := by simpa using (hasDerivAt_id t₀).const_mul ε
          exact h1.sub h2
        have h_ge : 0 ≤ st.u3 x₀ t₀ + g t₀ * psi1 R (st.u1 x₀ t₀) * st.u2 x₀ t₀ - ε :=
          hasDerivAt_nonneg_of_isMaxOn_Icc ht₀pos ht₀.2 (fun s hs => hmax_all x₀ s hs) ht_deriv
        rw [h_u2_0, mul_zero, add_zero] at h_ge
        linarith
    -- Lower bound: -st.u1 x t ≤ M1
    have hlow : -st.u1 x t ≤ M1 := by
      by_contra hgt
      push_neg at hgt
      let ε := (-st.u1 x t - M1) / (2 * T')
      have hε : 0 < ε := by positivity
      let w : ℝ × ℝ → ℝ := fun p => -st.u1 p.1 p.2 - ε * p.2
      have hw_c : ContinuousOn w (Icc 0 (2 * L) ×ˢ Icc 0 T') :=
        (hgood.cont1.mono (Set.prod_mono (subset_univ _) (Icc_subset_Icc_right hT'T.le))).neg.sub
          ((by fun_prop : Continuous fun p : ℝ × ℝ => ε * p.2).continuousOn)
      have hcomp : IsCompact (Icc (0 : ℝ) (2 * L) ×ˢ Icc (0 : ℝ) T') := isCompact_Icc.prod isCompact_Icc
      have hne : (Icc (0 : ℝ) (2 * L) ×ˢ Icc (0 : ℝ) T').Nonempty := ⟨(0, 0), ⟨left_mem_Icc.mpr hP.le, left_mem_Icc.mpr hT'0.le⟩⟩
      obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hmax⟩ := hcomp.exists_isMaxOn hne hw_c
      have hmax_all : ∀ y, ∀ s ∈ Icc (0 : ℝ) T', w (y, s) ≤ w (x₀, t₀) := fun y s hs => by
        let k : ℤ := ⌊y / (2 * L)⌋
        have h1 : 0 ≤ y - (k : ℝ) * (2 * L) := by
          have := (le_div_iff₀ hP).mp (Int.floor_le (y / (2 * L))); linarith
        have h2 : y - (k : ℝ) * (2 * L) ≤ 2 * L := by
          have := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (y / (2 * L))); linarith
        have heq : st.u1 (y - (k : ℝ) * (2 * L)) s = st.u1 y s := by
          simpa [sub_eq_add_neg] using periodic_zsmul (hgood.per1 s ⟨hs.1, le_trans hs.2 hT'T.le⟩) (-k) y
        have := hmax (show ((y - (k : ℝ) * (2 * L), s) : ℝ × ℝ) ∈ Icc (0 : ℝ) (2 * L) ×ˢ Icc (0 : ℝ) T' from ⟨⟨h1, h2⟩, hs⟩)
        simpa [w, heq] using this
      rcases eq_or_lt_of_le ht₀.1 with h0 | ht₀pos
      · have h0' : t₀ = 0 := h0.symm
        subst h0'
        have hle := hmax_all x t htT'
        simp only [w, mul_zero, sub_zero] at hle
        rw [hu10 x₀] at hle
        have h1 : -deriv u₀ x₀ ≤ M1 := by linarith [(abs_le.mp (hM1 x₀)).1]
        have h2 : ε * t ≤ ε * T' := by gcongr; exact htT'.2
        have h3 : ε * T' = (-st.u1 x t - M1) / 2 := by simp only [ε]; field_simp [hT'0.ne']
        linarith
      · have ht₀_in : t₀ ∈ Ioo (0 : ℝ) T := ⟨ht₀pos, lt_of_le_of_lt ht₀.2 hT'T⟩
        have hx_max : IsLocalMax (fun y => -st.u1 y t₀) x₀ := by
          rw [IsLocalMax, IsMaxFilter]
          refine Filter.Eventually.of_forall fun y => ?_
          have := hmax_all y t₀ ht₀
          simp only [w] at this; linarith
        have h_u2_0 : st.u2 x₀ t₀ = 0 := by
          have h1 := ((hgood.hd2 t₀ ⟨ht₀.1, le_trans ht₀.2 hT'T.le⟩ x₀).neg).deriv
          have h2 : deriv (-fun y => st.u1 y t₀) x₀ = 0 := hx_max.deriv_eq_zero
          linarith
        have h_u3_ge : -st.u3 x₀ t₀ ≤ 0 :=
          isLocalMax_deriv_deriv_nonpos (f := fun y => -st.u1 y t₀) (f' := fun y => -st.u2 y t₀)
            (f'' := fun y => -st.u3 y t₀) (x₀ := x₀) hx_max (fun y => (hgood.hd2 t₀ ⟨ht₀.1, le_trans ht₀.2 hT'T.le⟩ y).neg)
            (hgood.hd3 t₀ ⟨ht₀.1, le_trans ht₀.2 hT'T.le⟩ x₀).neg
        have ht_deriv : HasDerivAt (fun s => w (x₀, s))
            (-(st.u3 x₀ t₀ + g t₀ * psi1 R (st.u1 x₀ t₀) * st.u2 x₀ t₀) - ε) t₀ := by
          have h1 := (hu1_t x₀ t₀ ht₀_in).neg
          have h2 : HasDerivAt (fun s => ε * s) ε t₀ := by simpa using (hasDerivAt_id t₀).const_mul ε
          exact h1.sub h2
        have h_ge : 0 ≤ -(st.u3 x₀ t₀ + g t₀ * psi1 R (st.u1 x₀ t₀) * st.u2 x₀ t₀) - ε :=
          hasDerivAt_nonneg_of_isMaxOn_Icc ht₀pos ht₀.2 (fun s hs => hmax_all x₀ s hs) ht_deriv
        rw [h_u2_0, mul_zero, add_zero] at h_ge
        linarith
    exact abs_le.mpr ⟨by linarith, hup⟩
  refine ⟨st, hgood, hu0, heq_u, heq_u1X, fun x t ht => ?_⟩
  have hbd : |st.u1 x t| ≤ R := le_trans (hmax_princ x t ht) hR.le
  have h1 := hu_t x t ht
  rwa [psi_eq_sq hbd] at h1

end OMA.P_mo_235410

theorem OMA.solution : type_of% @OMA.S_mo_235410.main := by
  intro L hL g hg_c hg_b u₀ hu₀_s hu₀_p
  have hP : 0 < 2 * L := by linarith
  have hu₀1_s : ContDiff ℝ (⊤ : ℕ∞) (deriv u₀) := hu₀_s.deriv'
  obtain ⟨M1, hM1_0, hM1⟩ := OMA.P_mo_235410.periodic_exists_bound hP hu₀1_s.continuous
    (OMA.P_mo_235410.periodic_deriv hu₀_p)
  let R : ℝ := M1 + 1
  have hR : M1 < R := by linarith
  have hRpos : 0 < R := by linarith
  have hsol : ∀ n : ℕ, ∃ st : OMA.P_mo_235410.PicardState,
      OMA.P_mo_235410.GoodState (2 * L) ((n : ℝ) + 2) st ∧
      (∀ x, st.u x 0 = u₀ x) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) + 2),
        st.u x t = OMA.P_mo_235410.heat u₀ x t +
          OMA.P_mo_235410.duhamel (fun y s => g s * OMA.P_mo_235410.psi R (st.u1 y s)) x t) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) + 2),
        st.u1 x t = OMA.P_mo_235410.heat (deriv u₀) x t +
          OMA.P_mo_235410.duhamelX (fun y s => g s * OMA.P_mo_235410.psi R (st.u1 y s)) x t) ∧
      (∀ x, ∀ t ∈ Ioo (0 : ℝ) ((n : ℝ) + 2),
        HasDerivAt (fun s => st.u x s) (st.u2 x t + g t * (st.u1 x t) ^ 2) t) := fun n =>
    OMA.P_mo_235410.exists_classical_solution_with_R hL (by positivity) hR hM1_0 hg_c hg_b hu₀_s hu₀_p hM1
  choose sol hgood h0 heq_u heq_u1X hpde using hsol
  -- Consistency: for m ≤ n, sol m and sol n agree on [0, m + 2]
  have hcompat : ∀ m n : ℕ, m ≤ n → ∀ x, ∀ t ∈ Icc (0 : ℝ) ((m : ℝ) + 2),
      (sol m).u x t = (sol n).u x t := by
    intro m n hmn
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hsub : Icc (0 : ℝ) ((m : ℝ) + 2) ⊆ Icc (0 : ℝ) ((n : ℝ) + 2) := Icc_subset_Icc_right hle
    have hgn_restr : OMA.P_mo_235410.GoodState (2 * L) ((m : ℝ) + 2) (sol n) :=
      ⟨(hgood n).cont0.mono (Set.prod_mono Subset.rfl hsub),
       (hgood n).cont1.mono (Set.prod_mono Subset.rfl hsub),
       (hgood n).cont2.mono (Set.prod_mono Subset.rfl hsub),
       (hgood n).cont3.mono (Set.prod_mono Subset.rfl hsub),
       fun t ht => (hgood n).per0 t (hsub ht),
       fun t ht => (hgood n).per1 t (hsub ht),
       fun t ht => (hgood n).per2 t (hsub ht),
       fun t ht => (hgood n).per3 t (hsub ht),
       fun t ht => (hgood n).hd1 t (hsub ht),
       fun t ht => (hgood n).hd2 t (hsub ht),
       fun t ht => (hgood n).hd3 t (hsub ht)⟩
    exact OMA.P_mo_235410.truncated_solution_unique hL (by positivity) hRpos hg_c hg_b
      (hgood m) hgn_restr (heq_u m) (fun x t ht => heq_u n x t (hsub ht))
      (heq_u1X m) (fun x t ht => heq_u1X n x t (hsub ht))
  -- Define global u
  let u : ℝ → ℝ → ℝ := fun x t => (sol ⌊max t 0⌋₊).u x t
  have hu_eq : ∀ n : ℕ, ∀ x, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) + 2), u x t = (sol n).u x t := fun n x t ht => by
    simp only [u]
    by_cases hle : ⌊max t 0⌋₊ ≤ n
    · exact hcompat ⌊max t 0⌋₊ n hle x t ⟨ht.1, by
        have hlt : t < (⌊max t 0⌋₊ : ℝ) + 1 := by
          have h := Nat.lt_floor_add_one (max t 0)
          have h' := le_max_left t 0
          linarith
        linarith⟩
    · exact (hcompat n ⌊max t 0⌋₊ (le_of_not_ge hle) x t ht).symm
  have hu_deriv1 : ∀ n : ℕ, ∀ x, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) + 2),
      HasDerivAt (fun y => u y t) ((sol n).u1 x t) x := fun n x t ht => by
    have heq : (fun y => u y t) = fun y => (sol n).u y t := funext fun y => hu_eq n y t ht
    rw [heq]; exact (hgood n).hd1 t ht x
  have hu_deriv2 : ∀ n : ℕ, ∀ x, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) + 2),
      HasDerivAt (fun y => deriv (fun z => u z t) y) ((sol n).u2 x t) x := fun n x t ht => by
    have heq : (fun y => deriv (fun z => u z t) y) = fun y => (sol n).u1 y t :=
      funext fun y => (hu_deriv1 n y t ht).deriv
    rw [heq]; exact (hgood n).hd2 t ht x
  have hu_iter2 : ∀ n : ℕ, ∀ x, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) + 2),
      iteratedDeriv 2 (fun y => u y t) x = (sol n).u2 x t := fun n x t ht => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hu_deriv2 n x t ht).deriv
  have hu_tderiv : ∀ n : ℕ, ∀ x, ∀ t ∈ Ioo (0 : ℝ) ((n : ℝ) + 2),
      HasDerivAt (fun s => u x s) ((sol n).u2 x t + g t * ((sol n).u1 x t) ^ 2) t := fun n x t ht => by
    have hev : (fun s => u x s) =ᶠ[𝓝 t] fun s => (sol n).u x s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hu_eq n x s ⟨hs.1.le, hs.2.le⟩
    exact (hpde n x t ht).congr_of_eventuallyEq hev
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. ContinuousOn u (univ ×ˢ Ici 0)
    intro ⟨x, t⟩ ⟨_, ht⟩
    let n := ⌊t⌋₊
    have ht_lt : t < (n : ℝ) + 2 := by linarith [Nat.lt_floor_add_one t]
    have hnhds : univ ×ˢ Icc (0 : ℝ) ((n : ℝ) + 2) ∈ 𝓝[univ ×ˢ Ici (0 : ℝ)] (x, t) := by
      have hopen : univ ×ˢ Iio ((n : ℝ) + 2) ∈ 𝓝 (x, t) :=
        (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, ht_lt⟩
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ hopen) ?_
      rintro ⟨y, s⟩ ⟨⟨_, hs0⟩, ⟨_, hs2⟩⟩
      exact ⟨trivial, hs0, hs2.le⟩
    have hcw := ((hgood n).cont0 (x, t) ⟨trivial, ht, ht_lt.le⟩).mono_of_mem_nhdsWithin hnhds
    refine hcw.congr_of_eventuallyEq ?_ (hu_eq n x t ⟨ht, ht_lt.le⟩)
    filter_upwards [hnhds] with ⟨y, s⟩ ⟨_, hs⟩
    exact hu_eq n y s hs
  · -- 2. u x 0 = u₀ x
    intro x
    rw [hu_eq 0 x 0 ⟨le_rfl, by norm_num⟩, h0 0 x]
  · -- 3. Periodic in x
    intro t ht
    let n := ⌊t⌋₊
    have ht_le : t ≤ (n : ℝ) + 2 := by linarith [Nat.lt_floor_add_one t]
    intro x
    show u (x + 2 * L) t = u x t
    rw [hu_eq n (x + 2 * L) t ⟨ht, ht_le⟩, hu_eq n x t ⟨ht, ht_le⟩]
    exact (hgood n).per0 t ⟨ht, ht_le⟩ x
  · -- 4. ContDiff ℝ 2 (fun x => u x t) for t > 0
    intro t ht
    let n := ⌊t⌋₊
    have ht_mem : t ∈ Icc (0 : ℝ) ((n : ℝ) + 2) := ⟨ht.le, by linarith [Nat.lt_floor_add_one t]⟩
    have hc2 : Continuous (fun y => (sol n).u2 y t) :=
      (hgood n).cont2.comp_continuous (Continuous.prodMk_left t) (fun y => ⟨trivial, ht_mem⟩)
    have hcd1 : ContDiff ℝ 1 (fun y => (sol n).u1 y t) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiff_succ_iff_deriv]
      refine ⟨fun y => ((hgood n).hd2 t ht_mem y).differentiableAt, by simp, ?_⟩
      have heq : deriv (fun y => (sol n).u1 y t) = fun y => (sol n).u2 y t :=
        funext fun y => ((hgood n).hd2 t ht_mem y).deriv
      rw [heq]; exact contDiff_zero.mpr hc2
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hu_deriv1 n y t ht_mem).differentiableAt, by simp, ?_⟩
    have heq : deriv (fun y => u y t) = fun y => (sol n).u1 y t :=
      funext fun y => (hu_deriv1 n y t ht_mem).deriv
    rw [heq]; exact hcd1
  · -- 5. DifferentiableAt ℝ (fun s => u x s) t
    intro x t ht
    let n := ⌊t⌋₊
    have ht_mem : t ∈ Ioo (0 : ℝ) ((n : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
    exact (hu_tderiv n x t ht_mem).differentiableAt
  · -- 6. ContinuousOn u_t (univ ×ˢ Ioi 0)
    intro ⟨x, t⟩ ⟨_, ht⟩
    let n := ⌊t⌋₊
    have ht_lt : t < (n : ℝ) + 2 := by linarith [Nat.lt_floor_add_one t]
    have hnhds : univ ×ˢ Ioo (0 : ℝ) ((n : ℝ) + 2) ∈ 𝓝[univ ×ˢ Ioi (0 : ℝ)] (x, t) := by
      have hopen : univ ×ˢ Ioo (0 : ℝ) ((n : ℝ) + 2) ∈ 𝓝 (x, t) :=
        (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht, ht_lt⟩
      exact nhdsWithin_le_nhds hopen
    have hc_rhs : ContinuousOn (fun p : ℝ × ℝ => (sol n).u2 p.1 p.2 + g p.2 * ((sol n).u1 p.1 p.2) ^ 2)
        (univ ×ˢ Ioo 0 ((n : ℝ) + 2)) := by
      have hsub : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) ((n : ℝ) + 2) ⊆ (univ : Set ℝ) ×ˢ Icc 0 ((n : ℝ) + 2) :=
        Set.prod_mono Subset.rfl Ioo_subset_Icc_self
      exact ((hgood n).cont2.mono hsub).add
        ((hg_c.comp continuous_snd.continuousOn (fun p hp => hp.2.1.le)).mul (((hgood n).cont1.mono hsub).pow 2))
    have hcw := (hc_rhs (x, t) ⟨trivial, ht, ht_lt⟩).mono_of_mem_nhdsWithin hnhds
    refine hcw.congr_of_eventuallyEq ?_ (hu_tderiv n x t ⟨ht, ht_lt⟩).deriv
    filter_upwards [hnhds] with ⟨y, s⟩ ⟨_, hs⟩
    exact (hu_tderiv n y s hs).deriv
  · -- 7. ContinuousOn u_x (univ ×ˢ Ioi 0)
    intro ⟨x, t⟩ ⟨_, ht⟩
    let n := ⌊t⌋₊
    have ht_lt : t < (n : ℝ) + 2 := by linarith [Nat.lt_floor_add_one t]
    have hnhds : univ ×ˢ Icc (0 : ℝ) ((n : ℝ) + 2) ∈ 𝓝[univ ×ˢ Ioi (0 : ℝ)] (x, t) := by
      have hopen : univ ×ˢ Ioo (0 : ℝ) ((n : ℝ) + 2) ∈ 𝓝 (x, t) :=
        (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht, ht_lt⟩
      exact Filter.mem_of_superset (nhdsWithin_le_nhds hopen) (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
    have hcw := ((hgood n).cont1 (x, t) ⟨trivial, ht.le, ht_lt.le⟩).mono_of_mem_nhdsWithin hnhds
    refine hcw.congr_of_eventuallyEq ?_ (hu_deriv1 n x t ⟨ht.le, ht_lt.le⟩).deriv
    filter_upwards [hnhds] with ⟨y, s⟩ ⟨_, hs⟩
    exact (hu_deriv1 n y s hs).deriv
  · -- 8. ContinuousOn u_xx (univ ×ˢ Ioi 0)
    intro ⟨x, t⟩ ⟨_, ht⟩
    let n := ⌊t⌋₊
    have ht_lt : t < (n : ℝ) + 2 := by linarith [Nat.lt_floor_add_one t]
    have hnhds : univ ×ˢ Icc (0 : ℝ) ((n : ℝ) + 2) ∈ 𝓝[univ ×ˢ Ioi (0 : ℝ)] (x, t) := by
      have hopen : univ ×ˢ Ioo (0 : ℝ) ((n : ℝ) + 2) ∈ 𝓝 (x, t) :=
        (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht, ht_lt⟩
      exact Filter.mem_of_superset (nhdsWithin_le_nhds hopen) (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
    have hcw := ((hgood n).cont2 (x, t) ⟨trivial, ht.le, ht_lt.le⟩).mono_of_mem_nhdsWithin hnhds
    refine hcw.congr_of_eventuallyEq ?_ (hu_iter2 n x t ⟨ht.le, ht_lt.le⟩)
    filter_upwards [hnhds] with ⟨y, s⟩ ⟨_, hs⟩
    exact hu_iter2 n y s hs
  · -- 9. Pointwise PDE
    intro x t ht
    let n := ⌊t⌋₊
    have ht_mem : t ∈ Ioo (0 : ℝ) ((n : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
    have ht_icc : t ∈ Icc (0 : ℝ) ((n : ℝ) + 2) := Ioo_subset_Icc_self ht_mem
    rw [(hu_tderiv n x t ht_mem).deriv, hu_iter2 n x t ht_icc, (hu_deriv1 n x t ht_icc).deriv]

import OMAStatements.S_arxiv_2307_00087

/-!
# The periodic cylinder for the generalized Chazy equation

This proves Conjecture 1 of Llibre, Novaes, and Valls (arXiv:2307.00087).
The positive half of the trajectory is obtained by shooting in polynomial
coordinates. Conservation bounds force a finite transverse return, and the
return height changes sign after adding the initial height. Reflection gives
a periodic integral trajectory, and the weighted dilations give the cylinder.

Credit: @kent234535
-/

namespace OMA.ChazyShooting

open Set MeasureTheory
open scoped Interval
open scoped NNReal Topology
open OMA.S_arxiv_2307_00087

abbrev PhaseCircle := OMA.S_arxiv_2307_00087.Circle

noncomputable def positiveField (q : ℕ) (p : Phase) : Phase :=
  ![p 1, p 2 - (p 0) ^ q * p 1, -(p 0) ^ (q - 1) * (p 1) ^ 2]

noncomputable def physicalCoordinates (q : ℕ) (p : Phase) : Phase :=
  ![p 0, p 1, p 2 - (p 0) ^ q * p 1]

noncomputable def positiveInvariant (p : Phase) : ℝ :=
  p 0 * p 2 - (p 1) ^ 2 / 2

noncomputable def invariant (q : ℕ) (p : Phase) : ℝ :=
  p 0 * p 2 - (p 1) ^ 2 / 2 + p 0 * |p 0| ^ q * p 1

theorem positiveField_contDiff (q : ℕ) : ContDiff ℝ 1 (positiveField q) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [positiveField] <;> fun_prop

/-- A smooth cut-off agrees with the polynomial field on the specified ball. -/
theorem exists_cutoff_field (q : ℕ) {radius : ℝ} (hradius : 0 < radius) :
    ∃ G : Phase → Phase,
      (∀ p ∈ Metric.closedBall (0 : Phase) radius, G p = positiveField q p) ∧
      HasCompactSupport G ∧ ContDiff ℝ 1 G := by
  let bump : ContDiffBump (0 : Phase) :=
    ⟨radius, radius + 1, hradius, by linarith⟩
  refine ⟨(bump : Phase → ℝ) • positiveField q, ?_, bump.hasCompactSupport.smul_right,
    bump.contDiff.smul (positiveField_contDiff q)⟩
  intro point hpoint
  change bump point • positiveField q point = _
  rw [bump.one_of_mem_closedBall hpoint, one_smul]

/-- A compactly supported smooth field has a jointly continuous flow on any
chosen compact time interval, with the initial state ranging over a ball. -/
theorem finiteTimeFlow (G : Phase → Phase) (hG : ContDiff ℝ 1 G)
    (hcompact : HasCompactSupport G) (p : Phase) {T : ℝ} (hT : 0 < T) :
    ∃ flow : Phase × ℝ → Phase,
      ContinuousOn flow (Metric.closedBall p 5 ×ˢ Icc (-T) T) ∧
      ∀ u ∈ Metric.closedBall p 5, flow (u, 0) = u ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => flow (u, s)) (G (flow (u, t))) t := by
  obtain ⟨K, hK⟩ := hG.lipschitzWith_of_hasCompactSupport hcompact one_ne_zero
  obtain ⟨bound, hbound⟩ := hG.continuous.bounded_above_of_compact_support hcompact
  let L : ℝ≥0 := ⟨max bound 0, le_max_right _ _⟩
  let a : ℝ≥0 := ⟨(L : ℝ) * T + 5, by positivity⟩
  let t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have picard : IsPicardLindelof (fun _ => G) t₀ p a 5 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro u _
      exact (hbound u).trans (le_max_left _ _)
    · exact hK.lipschitzOnWith
    · change (L : ℝ) * max (T - 0) (0 - -T) ≤ (L : ℝ) * T + 5 - 5
      simp
  obtain ⟨flow, hflow, hcont⟩ :=
    picard.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨flow, hcont, fun u hu => ⟨(hflow u hu).1, ?_⟩⟩
  intro t ht
  exact ((hflow u hu).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem positiveInvariant_derivative (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {t : ℝ} (hu : HasDerivAt u (positiveField q (u t)) t) :
    HasDerivAt (fun s => positiveInvariant (u s)) 0 t := by
  have hx := hasDerivAt_pi.mp hu 0
  have hy := hasDerivAt_pi.mp hu 1
  have hZ := hasDerivAt_pi.mp hu 2
  change HasDerivAt (fun s => u s 0) (u t 1) t at hx
  change HasDerivAt (fun s => u s 1) (u t 2 - (u t 0) ^ q * u t 1) t at hy
  change HasDerivAt (fun s => u s 2) (-(u t 0) ^ (q - 1) * (u t 1) ^ 2) t at hZ
  have hpow : u t 0 * (u t 0) ^ (q - 1) = (u t 0) ^ q := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hq]
  have hder := (hx.mul hZ).sub ((hy.pow 2).div_const 2)
  change HasDerivAt (fun s => positiveInvariant (u s))
    (u t 1 * u t 2 + u t 0 * (-(u t 0) ^ (q - 1) * (u t 1) ^ 2) -
      ((2 : ℝ) * (u t 1) ^ 1 * (u t 2 - (u t 0) ^ q * u t 1)) / 2) t at hder
  have hzero :
      u t 1 * u t 2 + u t 0 * (-(u t 0) ^ (q - 1) * (u t 1) ^ 2) -
        ((2 : ℝ) * (u t 1) ^ 1 * (u t 2 - (u t 0) ^ q * u t 1)) / 2 = 0 := by
    calc
      _ = ((u t 0) ^ q - u t 0 * (u t 0) ^ (q - 1)) * (u t 1) ^ 2 := by ring
      _ = 0 := by rw [hpow, sub_self, zero_mul]
  rwa [hzero] at hder

theorem derivative_bound {f f' : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hk : ∀ t ∈ Ioo a b, f' t ≤ k) :
    f b ≤ f a + k * (b - a) := by
  have hanti : AntitoneOn (fun t => f t - k * t) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact hc.sub (continuous_const.mul continuous_id).continuousOn
    · rw [interior_Icc]
      intro t ht
      exact ((hd t ht).sub ((hasDerivAt_id t).const_mul k)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hder : HasDerivAt (fun s => f s - k * s) (f' t - k) t := by
        have hh := (hd t ht).sub ((hasDerivAt_id t).const_mul k)
        change HasDerivAt (fun s => f s - k * s) (f' t - k * 1) t at hh
        simpa only [mul_one] using hh
      rw [hder.deriv]
      exact sub_nonpos.mpr (hk t ht)
  linarith [hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

/-- On a compact interval a continuous scalar function has a first time at
or below a specified threshold, whenever it reaches the threshold. -/
theorem first_below {f : ℝ → ℝ} {a b h : ℝ} (hc : ContinuousOn f (Icc a b))
    (hstart : h < f a) (hreached : ∃ t ∈ Icc a b, f t ≤ h) :
    ∃ t ∈ Icc a b, a < t ∧ f t = h ∧ ∀ s ∈ Ico a t, h < f s := by
  let below := Icc a b ∩ f ⁻¹' Iic h
  have hk : IsCompact below :=
    hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc h
  have hn : below.Nonempty := by
    obtain ⟨t, ht, hx⟩ := hreached
    exact ⟨t, ht, hx⟩
  obtain ⟨t, ht, hmin⟩ := hk.exists_isLeast hn
  have htgt : a < t := lt_of_le_of_ne ht.1.1 fun hEq =>
    (not_le.mpr hstart) (hEq ▸ ht.2)
  have hbefore : ∀ s ∈ Ico a t, h < f s := by
    intro s hs
    by_contra! hx
    exact (not_le.mpr hs.2) (hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hx⟩)
  refine ⟨t, ht.1, htgt, le_antisymm ht.2 ?_, hbefore⟩
  by_contra! hlt
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc' htgt.le
    (hc.mono (Icc_subset_Icc_right ht.1.2)) ⟨hlt.le, hstart.le⟩
  have hst : s < t := lt_of_le_of_ne hs.2 (fun e => by rw [e] at heq; linarith)
  have := hbefore s ⟨hs.1, hst⟩
  linarith

/-- A strict negative derivative at the threshold precludes upward
crossings. The derivative is assumed continuous up to the endpoints. -/
theorem stays_below {f f' : ℝ → ℝ} {a b k : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hcd : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hneg : ∀ t ∈ Icc a b, f t = k → f' t < 0) (hstart : f a ≤ k) :
    ∀ t ∈ Ioc a b, f t < k := by
  have hnear (s : ℝ) (hs : s ∈ Icc a b) (heq : f s = k) :
      ∃ e > (0 : ℝ), ∀ v ∈ Icc a b, |v - s| < e → f' v < 0 := by
    obtain ⟨e, he0, he⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hcd s hs).preimage_mem_nhdsWithin (Iio_mem_nhds (hneg s hs heq)))
    refine ⟨e, he0, fun v hv hd' => ?_⟩
    apply he
    exact ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hd', hv⟩
  have hfall {x y : ℝ} (hax : a ≤ x) (hyb : y ≤ b) (hxy : x < y)
      (hinner : ∀ v ∈ Ioo x y, f' v < 0) : f y < f x := by
    have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hax hyb
    have hanti : StrictAntiOn f (Icc x y) := by
      apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x y) (f' := f') (hc.mono hs)
      · rw [interior_Icc]
        intro v hv
        exact (hd v ⟨hax.trans_lt hv.1, hv.2.trans_le hyb⟩).hasDerivWithinAt
      · rwa [interior_Icc]
    exact hanti (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  intro t ht
  obtain ⟨a₀, haxa, hax, hbelow⟩ : ∃ a₀, a ≤ a₀ ∧ a₀ < t ∧ f a₀ < k := by
    rcases lt_or_eq_of_le hstart with hlt | heq
    · exact ⟨a, le_rfl, ht.1, hlt⟩
    · obtain ⟨e, he0, he⟩ := hnear a ⟨le_rfl, ht.1.le.trans ht.2⟩ heq
      let a₀ := a + min e (t - a) / 2
      have hstep : 0 < min e (t - a) := lt_min he0 (sub_pos.mpr ht.1)
      have haa₀ : a < a₀ := by dsimp [a₀]; linarith
      have ha₀t : a₀ < t := by dsimp [a₀]; linarith [min_le_right e (t - a)]
      have hfa₀ := hfall le_rfl (ha₀t.le.trans ht.2) haa₀ (by
        intro v hv
        apply he v ⟨hv.1.le, hv.2.le.trans (ha₀t.le.trans ht.2)⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
        dsimp [a₀] at hv
        linarith [hv.2, min_le_left e (t - a)])
      exact ⟨a₀, haa₀.le, ha₀t, heq ▸ hfa₀⟩
  by_contra! htlarge
  have hc₀ := hc.mono (Icc_subset_Icc haxa ht.2)
  obtain ⟨s, hs, ha₀s, hEq, hbefore⟩ := first_below (f := fun v => -f v)
    (h := -k) hc₀.neg (neg_lt_neg hbelow) ⟨t, ⟨hax.le, le_rfl⟩, neg_le_neg htlarge⟩
  have hfs : f s = k := by linarith
  obtain ⟨e, he0, he⟩ := hnear s ⟨haxa.trans hs.1, hs.2.trans ht.2⟩ hfs
  let v := s - min e (s - a₀) / 2
  have hstep : 0 < min e (s - a₀) := lt_min he0 (sub_pos.mpr ha₀s)
  have hvs : v < s := by dsimp [v]; linarith
  have ha₀v : a₀ ≤ v := by dsimp [v]; linarith [min_le_right e (s - a₀)]
  have hback := hfall (haxa.trans ha₀v) (hs.2.trans ht.2) hvs (by
    intro w hw
    apply he w ⟨haxa.trans (ha₀v.trans hw.1.le), hw.2.le.trans (hs.2.trans ht.2)⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hw.2.le)]
    dsimp [v] at hw
    linarith [hw.1, min_le_left e (s - a₀)])
  have hfb := hbefore v ⟨ha₀v, hvs⟩
  linarith

theorem positiveInvariant_eq (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (positiveField q (u t)) t) :
    positiveInvariant (u b) = positiveInvariant (u a) := by
  have hc' : ContinuousOn (fun t => positiveInvariant (u t)) (Icc a b) := by
    have hcontinuous : Continuous positiveInvariant := by
      unfold positiveInvariant
      fun_prop
    exact hcontinuous.comp_continuousOn hc
  have hup := derivative_bound hab hc' (fun t ht => positiveInvariant_derivative q hq (hd t ht))
    (fun _ _ => le_rfl)
  have hdown := derivative_bound hab hc'.neg
    (fun t ht => (positiveInvariant_derivative q hq (hd t ht)).neg)
    (fun _ _ => le_rfl)
  simp only [Pi.neg_apply, neg_zero, zero_mul, add_zero] at hup hdown
  linarith

theorem normalized_power_derivative (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {t : ℝ} (hu : HasDerivAt u (positiveField q (u t)) t) :
    HasDerivAt (fun s => (u s 0) ^ q / (q : ℝ)) ((u t 0) ^ (q - 1) * u t 1) t := by
  have hx : HasDerivAt (fun s => u s 0) (u t 1) t := hasDerivAt_pi.mp hu 0
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hder := (hx.pow q).div_const (q : ℝ)
  change HasDerivAt (fun s => (u s 0) ^ q / (q : ℝ))
    ((q : ℝ) * (u t 0) ^ (q - 1) * u t 1 / (q : ℝ)) t at hder
  have heq : (q : ℝ) * (u t 0) ^ (q - 1) * u t 1 / (q : ℝ) =
      (u t 0) ^ (q - 1) * u t 1 := by field_simp
  rwa [heq] at hder

theorem nonincreasing_shifted_Z (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {a b k : ℝ} (hab : a ≤ b) (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (positiveField q (u t)) t)
    (hx : ∀ t ∈ Ioo a b, 0 ≤ u t 0)
    (hy : ∀ t ∈ Ioo a b, 0 ≤ u t 1)
    (hy' : ∀ t ∈ Ioo a b, k ≤ u t 1) :
    u b 2 + k * ((u b 0) ^ q / (q : ℝ)) ≤ u a 2 + k * ((u a 0) ^ q / (q : ℝ)) := by
  let shifted (t : ℝ) : ℝ := u t 2 + k * ((u t 0) ^ q / (q : ℝ))
  have hcont : ContinuousOn shifted (Icc a b) := by
    dsimp [shifted]
    fun_prop
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt shifted (-(u t 0) ^ (q - 1) * (u t 1) ^ 2 +
        k * ((u t 0) ^ (q - 1) * u t 1)) t :=
    (hasDerivAt_pi.mp (hd t ht) 2).add ((normalized_power_derivative q hq (hd t ht)).const_mul k)
  have hle (t : ℝ) (ht : t ∈ Ioo a b) :
      -(u t 0) ^ (q - 1) * (u t 1) ^ 2 + k * ((u t 0) ^ (q - 1) * u t 1) ≤ 0 := by
    calc
      _ = (u t 0) ^ (q - 1) * u t 1 * (k - u t 1) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (pow_nonneg (hx t ht) _) (hy t ht)) (sub_nonpos.mpr (hy' t ht))
  simpa [shifted] using (derivative_bound hab hcont hder hle)

theorem initial_rise_bound (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {a b : ℝ} (ha : a ≤ 4) (hb : 0 ≤ b)
    (hinit : u 0 = ![0, 1, a]) (hc : ContinuousOn u (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt u (positiveField q (u t)) t)
    (hx : ∀ t ∈ Ioo 0 b, 0 ≤ u t 0)
    (hy : ∀ t ∈ Ioo 0 b, (1 / 2 : ℝ) ≤ u t 1) :
    b / 2 ≤ u b 0 ∧ u b 0 < 10 * ((q : ℝ) + 1) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hx0 : u 0 0 = 0 := by rw [hinit]; rfl
  have hZ0 : u 0 2 = a := by rw [hinit]; rfl
  have hdx : ∀ t ∈ Ioo 0 b, HasDerivAt (fun s => u s 0) (u t 1) t :=
    fun t ht => hasDerivAt_pi.mp (hd t ht) 0
  have hcx : ContinuousOn (fun t => u t 0) (Icc 0 b) := (continuous_apply 0).comp_continuousOn hc
  have hlower := derivative_bound hb hcx.neg (fun t ht => (hdx t ht).neg)
    (k := -(1 / 2 : ℝ)) (fun t ht => neg_le_neg (hy t ht))
  simp only [Pi.neg_apply, hx0, neg_zero, zero_add, sub_zero] at hlower
  refine ⟨by linarith, ?_⟩
  have hZ := nonincreasing_shifted_Z q hq hb hc hd hx
    (fun t ht => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hy t ht)) hy
  rw [hx0, hZ0, zero_pow hq.ne', zero_div, mul_zero, add_zero] at hZ
  have hinv := positiveInvariant_eq q hq hb hc hd
  rw [hinit] at hinv
  change u b 0 * u b 2 - (u b 1) ^ 2 / 2 = 0 * a - (1 : ℝ) ^ 2 / 2 at hinv
  by_contra! hbig
  have hxone : 1 ≤ u b 0 := by linarith
  have hpow : u b 0 ≤ (u b 0) ^ q := le_self_pow₀ hxone hq.ne'
  have hdiv : 10 ≤ (u b 0) ^ q / (q : ℝ) :=
    (le_div_iff₀ hqR).2 (by linarith)
  have hzneg : u b 2 ≤ -1 := by linarith
  have hprod : u b 0 * u b 2 ≤ u b 2 := by
    simpa using (mul_le_mul_of_nonpos_right hxone (by linarith : u b 2 ≤ 0))
  nlinarith [sq_nonneg (u b 1)]

theorem positive_Z_bound (q : ℕ) {u : ℝ → Phase} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (positiveField q (u t)) t)
    (hx : ∀ t ∈ Ioo a b, 0 ≤ u t 0) :
    u b 2 ≤ u a 2 := by
  have hcz : ContinuousOn (fun t => u t 2) (Icc a b) :=
    (continuous_apply 2).comp_continuousOn hc
  have hdz (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => u s 2) (-(u t 0) ^ (q - 1) * (u t 1) ^ 2) t :=
    hasDerivAt_pi.mp (hd t ht) 2
  have h := derivative_bound hab hcz hdz (fun t ht =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg (hx t ht) _)) (sq_nonneg _))
  simpa using h

/-- As long as the first coordinate is in a fixed nonnegative interval,
the conserved quantity controls velocity, and the last coordinate has an
explicit derivative bound. -/
theorem phase_norm_bound (q : ℕ) (hq : 0 < q) {u : ℝ → Phase} {a b R B : ℝ}
    (hb : 0 ≤ b) (hR : 0 ≤ R) (ha : a ∈ Icc (0 : ℝ) 4)
    (hinit : u 0 = ![0, 1, a]) (hc : ContinuousOn u (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt u (positiveField q (u t)) t)
    (hX : ∀ t ∈ Icc 0 b, u t 0 ∈ Icc (0 : ℝ) R)
    (hB₁ : R < B) (hB₂ : 1 + 8 * R < B)
    (hB₃ : 4 + R ^ (q - 1) * (1 + 8 * R) ^ 2 * b < B) :
    ‖u b‖ < B := by
  have hZ0 : u 0 2 = a := by rw [hinit]; rfl
  have hZ (t : ℝ) (ht : t ∈ Icc 0 b) : u t 2 ≤ a := by
    rw [← hZ0]
    exact positive_Z_bound q ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs => (hX s ⟨hs.1.le, hs.2.le.trans ht.2⟩).1)
  have hY (t : ℝ) (ht : t ∈ Icc 0 b) : |u t 1| ≤ 1 + 8 * R := by
    have hE := positiveInvariant_eq q hq ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
    rw [hinit] at hE
    change u t 0 * u t 2 - (u t 1) ^ 2 / 2 = 0 * a - (1 : ℝ)^2 / 2 at hE
    have hmul : u t 0 * u t 2 ≤ R * 4 :=
      (mul_le_mul_of_nonneg_left ((hZ t ht).trans ha.2) (hX t ht).1).trans
        (mul_le_mul_of_nonneg_right (hX t ht).2 (by norm_num))
    have hsquare : (u t 1) ^ 2 ≤ 1 + 8 * R := by nlinarith
    have hbig : (1 : ℝ) ≤ 1 + 8 * R := by linarith
    rw [← sq_abs (u t 1)] at hsquare
    by_contra! hcontra
    have hstrict := mul_self_lt_mul_self (by linarith : 0 ≤ 1 + 8 * R) hcontra
    nlinarith
  have hdZ (t : ℝ) (ht : t ∈ Ioo 0 b) :
      HasDerivAt (fun s => -u s 2) ((u t 0) ^ (q - 1) * (u t 1) ^ 2) t := by
    have h := (hasDerivAt_pi.mp (hd t ht) 2).neg
    change HasDerivAt (fun s => -u s 2) (-(-(u t 0) ^ (q - 1) * (u t 1) ^ 2)) t at h
    simpa only [neg_mul, neg_neg] using h
  have hnegZ := derivative_bound hb ((continuous_apply 2).comp_continuousOn hc).neg hdZ
    (k := R ^ (q - 1) * (1 + 8 * R) ^ 2) (by
      intro t ht
      rw [← sq_abs (u t 1)]
      exact mul_le_mul
        (pow_le_pow_left₀ (hX t ⟨ht.1.le, ht.2.le⟩).1
          (hX t ⟨ht.1.le, ht.2.le⟩).2 _)
        (pow_le_pow_left₀ (abs_nonneg _) (hY t ⟨ht.1.le, ht.2.le⟩) _)
        (sq_nonneg _) (pow_nonneg hR _))
  change -u b 2 ≤ -u 0 2 + R ^ (q - 1) * (1 + 8 * R) ^ 2 * (b - 0) at hnegZ
  simp only [hZ0, sub_zero] at hnegZ
  have hbb : b ∈ Icc (0 : ℝ) b := ⟨hb, le_rfl⟩
  have hB : 0 < B := hR.trans_lt hB₁
  apply (pi_norm_lt_iff hB).2
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |u b 0| < B
    rw [abs_of_nonneg (hX b hbb).1]
    exact (hX b hbb).2.trans_lt hB₁
  · exact (hY b hbb).trans_lt hB₂
  · change |u b 2| < B
    have hnonneg : 0 ≤ R ^ (q - 1) * (1 + 8 * R) ^ 2 * b := by positivity
    have hzupper := (hZ b hbb).trans ha.2
    rw [abs_lt]
    constructor <;> linarith [ha.1]

theorem first_rising_phase (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {a A B : ℝ} (hAdef : A = 10 * ((q : ℝ) + 1))
    (ha : a ∈ Icc (0 : ℝ) 4) (hinit : u 0 = ![0, 1, a])
    (hc : ContinuousOn u (Icc 0 (2 * A)))
    (hd : ∀ t ∈ Ioo 0 (2 * A), ‖u t‖ ≤ B → HasDerivAt u (positiveField q (u t)) t)
    (hB₁ : A < B) (hB₂ : 1 + 8 * A < B)
    (hB₃ : 4 + A ^ (q - 1) * (1 + 8 * A) ^ 2 * (2 * A) < B) :
    ∃ t ∈ Ioc 0 (2 * A), u t 1 = 1 / 2 ∧ 0 < u t 0 ∧ u t 0 < A ∧
      (∀ s ∈ Ico 0 t, (1 / 2 : ℝ) < u s 1) ∧ (∀ s ∈ Icc 0 t, ‖u s‖ < B) := by
  have hA : 0 < A := by rw [hAdef]; positivity
  have hx0 : u 0 0 = 0 := by rw [hinit]; rfl
  have hy0 : u 0 1 = 1 := by rw [hinit]; rfl
  have hZ0 : u 0 2 = a := by rw [hinit]; rfl
  have hB : 0 < B := hA.trans hB₁
  have hB4 : 4 < B := by
    have : 0 ≤ A ^ (q - 1) * (1 + 8 * A) ^ 2 * (2 * A) := by positivity
    linarith
  let test (t : ℝ) : ℝ := min (u t 1 - 1 / 2) (B - ‖u t‖)
  have htestcont : ContinuousOn test (Icc 0 (2 * A)) := by
    dsimp [test]
    fun_prop
  have htest0 : 0 < test 0 := by
    have hnorm : ‖u 0‖ < B := by
      apply (pi_norm_lt_iff hB).2
      intro i
      rw [Real.norm_eq_abs]
      fin_cases i
      · change |u 0 0| < B
        simpa [hx0]
      · change |u 0 1| < B
        rw [hy0, abs_one]
        linarith
      · change |u 0 2| < B
        rw [hZ0, abs_of_nonneg ha.1]
        exact ha.2.trans_lt hB4
    exact lt_min (by rw [hy0]; norm_num) (sub_pos.mpr hnorm)
  have bounds_until (b : ℝ) (hb : b ∈ Icc (0 : ℝ) (2 * A))
      (hbefore : ∀ s ∈ Ioo 0 b, 0 < test s) :
      b / 2 ≤ u b 0 ∧ u b 0 < A ∧ ‖u b‖ < B := by
    have hcb := hc.mono (Icc_subset_Icc_right hb.2)
    have hdb (s : ℝ) (hs : s ∈ Ioo 0 b) : HasDerivAt u (positiveField q (u s)) s := by
      have hnorm : ‖u s‖ < B := sub_pos.mp ((lt_min_iff.mp (hbefore s hs)).2)
      exact hd s ⟨hs.1, hs.2.trans_le hb.2⟩ hnorm.le
    have hyb (s : ℝ) (hs : s ∈ Ioo 0 b) : (1 / 2 : ℝ) ≤ u s 1 :=
      (sub_pos.mp ((lt_min_iff.mp (hbefore s hs)).1)).le
    have hx_lower (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) : s / 2 ≤ u s 0 := by
      have hcx : ContinuousOn (fun t => u t 0) (Icc 0 s) :=
        (continuous_apply 0).comp_continuousOn (hcb.mono (Icc_subset_Icc_right hs.2))
      have h := derivative_bound hs.1 hcx.neg (f' := fun t => -u t 1)
        (fun t ht => (hasDerivAt_pi.mp (hdb t ⟨ht.1, ht.2.trans_le hs.2⟩) 0).neg)
        (k := -(1 / 2 : ℝ)) (fun t ht => neg_le_neg (hyb t ⟨ht.1, ht.2.trans_le hs.2⟩))
      simp only [Pi.neg_apply, hx0, neg_zero, zero_add, sub_zero] at h
      linarith
    have hx_upper (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) : u s 0 < A := by
      rw [hAdef]
      exact (initial_rise_bound q hq ha.2 hs.1 hinit
        (hcb.mono (Icc_subset_Icc_right hs.2))
        (fun t ht => hdb t ⟨ht.1, ht.2.trans_le hs.2⟩)
        (fun t ht => (by linarith [ht.1] : 0 ≤ t / 2).trans
          (hx_lower t ⟨ht.1.le, ht.2.le.trans hs.2⟩))
        (fun t ht => hyb t ⟨ht.1, ht.2.trans_le hs.2⟩)).2
    have hb' : b ∈ Icc (0 : ℝ) b := ⟨hb.1, le_rfl⟩
    refine ⟨hx_lower b hb', hx_upper b hb', phase_norm_bound q hq hb.1 hA.le ha hinit
      hcb hdb (fun s hs => ⟨(by linarith [hs.1] : 0 ≤ s / 2).trans (hx_lower s hs),
        (hx_upper s hs).le⟩) hB₁ hB₂ ?_⟩
    have hcoeff : 0 ≤ A ^ (q - 1) * (1 + 8 * A) ^ 2 := by positivity
    exact (add_le_add (le_refl 4) (mul_le_mul_of_nonneg_left hb.2 hcoeff)).trans_lt hB₃
  have hreach : ∃ t ∈ Icc (0 : ℝ) (2 * A), test t ≤ 0 := by
    by_contra! hnone
    have hbound := bounds_until (2 * A) ⟨by positivity, le_rfl⟩
      (fun s hs => hnone s ⟨hs.1.le, hs.2.le⟩)
    linarith [hbound.1, hbound.2.1]
  obtain ⟨t, ht, ht0, htestt, hbefore⟩ := first_below htestcont htest0 hreach
  have hbound := bounds_until t ht (fun s hs => hbefore s ⟨hs.1.le, hs.2⟩)
  have hyt : u t 1 = 1 / 2 := by
    have hleft : 0 ≤ u t 1 - 1 / 2 := htestt ▸ min_le_left _ _
    by_contra! hne
    have hpos : 0 < test t := lt_min (lt_of_le_of_ne hleft (by intro he; apply hne; linarith))
      (sub_pos.mpr hbound.2.2)
    linarith
  refine ⟨t, ⟨ht0, ht.2⟩, hyt, by linarith [hbound.1], hbound.2.1, ?_, ?_⟩
  · intro s hs
    exact sub_pos.mp ((lt_min_iff.mp (hbefore s hs)).1)
  · intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · exact hbound.2.2
    · exact sub_pos.mp ((lt_min_iff.mp (hbefore s ⟨hs.1, hst⟩)).2)

theorem second_rise_bound (q : ℕ) (hq : 0 < q) {u : ℝ → Phase} {a b A : ℝ}
    (hab : a ≤ b) (hxa : 0 < u a 0) (hxA : u a 0 ≤ A) (hxb : 0 ≤ u b 0)
    (hya : u a 1 = 1 / 2) (hi : positiveInvariant (u a) = -1 / 2)
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (positiveField q (u t)) t)
    (hx : ∀ t ∈ Ioo a b, 0 ≤ u t 0)
    (hy : ∀ t ∈ Ioo a b, 0 ≤ u t 1) :
    u b 0 ≤ 4 * A / 3 ∧ u b 1 ≤ 1 / 2 - (3 / (8 * A)) * (b - a) := by
  have hA : 0 < A := hxa.trans_le hxA
  have hprod : u a 0 * u a 2 = -(3 / 8 : ℝ) := by
    unfold positiveInvariant at hi
    rw [hya] at hi
    nlinarith
  have hza : u a 2 < 0 := by
    by_contra! hn
    linarith [mul_nonneg hxa.le hn]
  have hzbound : u a 2 ≤ -(3 / (8 * A)) := by
    rw [← neg_div, le_div_iff₀ (by positivity : 0 < 8 * A)]
    nlinarith [mul_le_mul_of_nonpos_right hxA hza.le]
  have hzb : u b 2 ≤ -(3 / (8 * A)) :=
    (positive_Z_bound q hab hc hd hx).trans hzbound
  have hinv := positiveInvariant_eq q hq hab hc hd
  rw [hi] at hinv
  unfold positiveInvariant at hinv
  have hxZ := mul_le_mul_of_nonneg_left hzb hxb
  constructor
  · by_contra! hlarge
    have hl : -(1 / 2 : ℝ) > u b 0 * (-(3 / (8 * A))) := by
      have hmul : (4 * A / 3) * (-(3 / (8 * A))) = -(1 / 2 : ℝ) := by
        field_simp [hA.ne']
        <;> ring
      rw [← hmul]
      exact mul_lt_mul_of_neg_right hlarge (neg_lt_zero.mpr (div_pos (by norm_num) (by positivity)))
    nlinarith [sq_nonneg (u b 1)]
  · have hcy : ContinuousOn (fun t => u t 1) (Icc a b) :=
      (continuous_apply 1).comp_continuousOn hc
    have hdy (t : ℝ) (ht : t ∈ Ioo a b) :
        HasDerivAt (fun s => u s 1) (u t 2 - (u t 0) ^ q * u t 1) t :=
      hasDerivAt_pi.mp (hd t ht) 1
    have hdybound (t : ℝ) (ht : t ∈ Ioo a b) :
        u t 2 - (u t 0) ^ q * u t 1 ≤ -(3 / (8 * A)) := by
      have hzt := positive_Z_bound q ht.1.le (hc.mono (Icc_subset_Icc_right ht.2.le))
        (fun s hs => hd s ⟨hs.1, hs.2.trans ht.2⟩)
        (fun s hs => hx s ⟨hs.1, hs.2.trans ht.2⟩)
      linarith [hzt.trans hzbound, mul_nonneg (pow_nonneg (hx t ht) q) (hy t ht)]
    have hyupper := derivative_bound hab hcy hdy hdybound
    rw [hya] at hyupper
    linarith

theorem increasing_X (q : ℕ) {u : ℝ → Phase} {a b : ℝ}
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (positiveField q (u t)) t)
    (hy : ∀ t ∈ Ioo a b, 0 ≤ u t 1) :
    MonotoneOn (fun t => u t 0) (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := fun t => u t 1)
    ((continuous_apply 0).comp_continuousOn hc)
  · rw [interior_Icc]
    exact fun t ht => (hasDerivAt_pi.mp (hd t ht) 0).hasDerivWithinAt
  · rwa [interior_Icc]

theorem second_rising_phase (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {a A R B start : ℝ}
    (hstart : start ∈ Ioc (0 : ℝ) (2 * A)) (ha : a ∈ Icc (0 : ℝ) 4)
    (hinit : u 0 = ![0, 1, a]) (hya : u start 1 = 1 / 2)
    (hxa : 0 < u start 0) (hxA : u start 0 ≤ A)
    (hearlyy : ∀ t ∈ Ico 0 start, 0 < u t 1)
    (hearlynorm : ∀ t ∈ Icc 0 start, ‖u t‖ < B)
    (hc : ContinuousOn u (Icc 0 (4 * A)))
    (hd : ∀ t ∈ Ioo 0 (4 * A), ‖u t‖ ≤ B → HasDerivAt u (positiveField q (u t)) t)
    (hR : 4 * A / 3 ≤ R) (hB₁ : R < B) (hB₂ : 1 + 8 * R < B)
    (hB₃ : 4 + R ^ (q - 1) * (1 + 8 * R) ^ 2 * (4 * A) < B) :
    ∃ peak ∈ Ioc start (start + 2 * A), u peak 1 = 0 ∧ 0 < u peak 0 ∧ u peak 0 ≤ R ∧
      (∀ t ∈ Ico 0 peak, 0 < u t 1) ∧ (∀ t ∈ Icc 0 peak, ‖u t‖ < B) := by
  have hA : 0 < A := hxa.trans_le hxA
  have hR0 : 0 ≤ R := by linarith
  have hEnd : start + 2 * A ≤ 4 * A := by linarith [hstart.2]
  have hx0 : u 0 0 = 0 := by rw [hinit]; rfl
  have hcEarly := hc.mono (Icc_subset_Icc_right (by linarith [hstart.2] : start ≤ 4 * A))
  have hdEarly (t : ℝ) (ht : t ∈ Ioo 0 start) :
      HasDerivAt u (positiveField q (u t)) t :=
    hd t ⟨ht.1, by linarith [ht.2, hstart.2]⟩ (hearlynorm t ⟨ht.1.le, ht.2.le⟩).le
  have hmonoEarly := increasing_X q hcEarly hdEarly
    (fun t ht => (hearlyy t ⟨ht.1.le, ht.2⟩).le)
  have hinvStart := positiveInvariant_eq q hq hstart.1.le hcEarly hdEarly
  rw [hinit] at hinvStart
  change positiveInvariant (u start) = 0 * a - (1 : ℝ)^2 / 2 at hinvStart
  norm_num at hinvStart
  let test (t : ℝ) : ℝ := min (u t 1) (B - ‖u t‖)
  have htestcont : ContinuousOn test (Icc start (start + 2 * A)) := by
    have hc' := hc.mono (Icc_subset_Icc hstart.1.le hEnd)
    dsimp [test]
    fun_prop
  have htestStart : 0 < test start :=
    lt_min (by rw [hya]; norm_num) (sub_pos.mpr (hearlynorm start ⟨hstart.1.le, le_rfl⟩))
  have bounds_until (b : ℝ) (hb : b ∈ Icc start (start + 2 * A))
      (hbefore : ∀ s ∈ Ioo start b, 0 < test s) :
      0 < u b 0 ∧ u b 0 ≤ R ∧ u b 1 ≤ 1 / 2 - (3 / (8 * A)) * (b - start) ∧ ‖u b‖ < B := by
    have hbEnd := hb.2.trans hEnd
    have hcb := hc.mono (Icc_subset_Icc_right hbEnd)
    have hcAfter := hc.mono (Icc_subset_Icc hstart.1.le hbEnd)
    have hdAfter (s : ℝ) (hs : s ∈ Ioo start b) : HasDerivAt u (positiveField q (u s)) s :=
      hd s ⟨hstart.1.trans hs.1, hs.2.trans_le hbEnd⟩
        (sub_pos.mp ((lt_min_iff.mp (hbefore s hs)).2)).le
    have hyAfter (s : ℝ) (hs : s ∈ Ioo start b) : 0 ≤ u s 1 :=
      ((lt_min_iff.mp (hbefore s hs)).1).le
    have hdAll (s : ℝ) (hs : s ∈ Ioo 0 b) : HasDerivAt u (positiveField q (u s)) s := by
      by_cases hs' : s ≤ start
      · exact hd s ⟨hs.1, hs.2.trans_le hbEnd⟩ (hearlynorm s ⟨hs.1.le, hs'⟩).le
      · exact hdAfter s ⟨lt_of_not_ge hs', hs.2⟩
    have hxNonneg (s : ℝ) (hs : s ∈ Icc start b) : 0 < u s 0 :=
      hxa.trans_le (increasing_X q hcAfter hdAfter hyAfter ⟨le_rfl, hb.1⟩ hs hs.1)
    have hafterBound (s : ℝ) (hs : s ∈ Icc start b) :
        u s 0 ≤ 4 * A / 3 ∧ u s 1 ≤ 1 / 2 - (3 / (8 * A)) * (s - start) :=
      second_rise_bound q hq hs.1 hxa hxA (hxNonneg s hs).le hya (by linarith [hinvStart])
        (hcAfter.mono (Icc_subset_Icc_right hs.2))
        (fun t ht => hdAfter t ⟨ht.1, ht.2.trans_le hs.2⟩)
        (fun t ht => (hxNonneg t ⟨ht.1.le, ht.2.le.trans hs.2⟩).le)
        (fun t ht => hyAfter t ⟨ht.1, ht.2.trans_le hs.2⟩)
    have hBall := phase_norm_bound q hq (hstart.1.le.trans hb.1) hR0 ha hinit hcb hdAll
      (R := R) (B := B) (by
        intro s hs
        by_cases hs' : s ≤ start
        · have hsub : s ∈ Icc (0 : ℝ) start := ⟨hs.1, hs'⟩
          refine ⟨hx0 ▸ hmonoEarly ⟨le_rfl, hstart.1.le⟩ hsub hs.1, ?_⟩
          exact (hmonoEarly hsub ⟨hstart.1.le, le_rfl⟩ hs').trans
            (hxA.trans (by linarith))
        · exact ⟨(hxNonneg s ⟨le_of_not_ge hs', hs.2⟩).le,
            (hafterBound s ⟨le_of_not_ge hs', hs.2⟩).1.trans hR⟩)
      hB₁ hB₂ (by
        have hp : 0 ≤ R ^ (q - 1) * (1 + 8 * R) ^ 2 := by positivity
        exact (add_le_add (le_refl 4) (mul_le_mul_of_nonneg_left hbEnd hp)).trans_lt hB₃)
    have hlast : b ∈ Icc start b := ⟨hb.1, le_rfl⟩
    exact ⟨hxNonneg b hlast, (hafterBound b hlast).1.trans hR, (hafterBound b hlast).2, hBall⟩
  have hreach : ∃ t ∈ Icc start (start + 2 * A), test t ≤ 0 := by
    by_contra! hnone
    have hbound := bounds_until (start + 2 * A) ⟨by linarith, le_rfl⟩
      (fun s hs => hnone s ⟨hs.1.le, hs.2.le⟩)
    have hr : (3 / (8 * A)) * (start + 2 * A - start) = (3 / 4 : ℝ) := by
      field_simp [hA.ne']
      <;> ring
    rw [hr] at hbound
    have := (lt_min_iff.mp (hnone (start + 2 * A) ⟨by linarith, le_rfl⟩)).1
    linarith [hbound.2.2.1]
  obtain ⟨t, ht, ht0, htestt, hbefore⟩ := first_below htestcont htestStart hreach
  have hbound := bounds_until t ht (fun s hs => hbefore s ⟨hs.1.le, hs.2⟩)
  have hyt : u t 1 = 0 := by
    have hleft : 0 ≤ u t 1 := htestt ▸ min_le_left _ _
    by_contra! hne
    have hpos : 0 < test t := lt_min (lt_of_le_of_ne hleft hne.symm)
      (sub_pos.mpr hbound.2.2.2)
    linarith
  refine ⟨t, ⟨ht0, ht.2⟩, hyt, hbound.1, hbound.2.1, ?_, ?_⟩
  · intro s hs
    by_cases hss : s < start
    · exact hearlyy s ⟨hs.1, hss⟩
    · exact (lt_min_iff.mp (hbefore s ⟨le_of_not_gt hss, hs.2⟩)).1
  · intro s hs
    by_cases hss : s ≤ start
    · exact hearlynorm s ⟨hs.1, hss⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hst
      · exact hbound.2.2.2
      · exact sub_pos.mp ((lt_min_iff.mp (hbefore s ⟨le_of_not_ge hss, hst⟩)).2)

theorem decreasing_X (q : ℕ) {u : ℝ → Phase} {a b : ℝ}
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (positiveField q (u t)) t)
    (hy : ∀ t ∈ Ioo a b, u t 1 ≤ 0) :
    AntitoneOn (fun t => u t 0) (Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (f' := fun t => u t 1)
    ((continuous_apply 0).comp_continuousOn hc)
  · rw [interior_Icc]
    exact fun t ht => (hasDerivAt_pi.mp (hd t ht) 0).hasDerivWithinAt
  · rwa [interior_Icc]

theorem descending_bounds (q : ℕ) {u : ℝ → Phase} {a b R γ η : ℝ}
    (hab : a ≤ b) (hR : 1 ≤ R) (hγ : 0 < γ) (hη : 0 < η) (hηγ : η ≤ γ / 2)
    (hηprod : R ^ q * η ≤ γ / 2)
    (hxa : u a 0 ≤ R) (hya : u a 1 = 0) (hZa : u a 2 ≤ -γ)
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (positiveField q (u t)) t)
    (hx : ∀ t ∈ Icc a b, 0 ≤ u t 0) :
    (∀ t ∈ Ioc a b, u t 1 < 0) ∧ (∀ t ∈ Icc a b, u t 0 ≤ R) ∧
      b ≤ a + 1 + R / η := by
  let dy (t : ℝ) : ℝ := u t 2 - (u t 0) ^ q * u t 1
  have hcy : ContinuousOn (fun t => u t 1) (Icc a b) :=
    (continuous_apply 1).comp_continuousOn hc
  have hcdy : ContinuousOn dy (Icc a b) := by
    dsimp [dy]
    fun_prop
  have hdy (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => u s 1) (dy t) t :=
    hasDerivAt_pi.mp (hd t ht) 1
  have hZupper (t : ℝ) (ht : t ∈ Icc a b) : u t 2 ≤ -γ :=
    (positive_Z_bound q ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs => hx s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).trans hZa
  have hneg : ∀ t ∈ Ioc a b, u t 1 < 0 :=
    stays_below hcy hcdy hdy (k := 0) (by
      intro t ht hz
      dsimp [dy]
      rw [hz, mul_zero, sub_zero]
      exact (hZupper t ht).trans_lt (neg_lt_zero.mpr hγ)) hya.le
  have hanti := decreasing_X q hc hd (fun t ht => (hneg t ⟨ht.1, ht.2.le⟩).le)
  have hXupper (t : ℝ) (ht : t ∈ Icc a b) : u t 0 ≤ R :=
    (hanti (left_mem_Icc.mpr hab) ht (by exact ht.1)).trans hxa
  refine ⟨hneg, hXupper, ?_⟩
  by_cases hshort : b ≤ a + 1
  · have : 0 ≤ R / η := by positivity
    linarith
  have hab₁ : a + 1 ≤ b := le_of_not_ge hshort
  have convertDy (t : ℝ) (ht : t ∈ Icc a b) (hylow : -η ≤ u t 1) : dy t ≤ -(γ / 2) := by
    have htmp : (u t 0) ^ q * (-u t 1) ≤ R ^ q * η := by
      have hyupper : u t 1 ≤ 0 := by
        rcases eq_or_lt_of_le ht.1 with hEq | hLt
        · simpa [← hEq, hya]
        · exact (hneg t ⟨hLt, ht.2⟩).le
      exact mul_le_mul (pow_le_pow_left₀ (hx t ht) (hXupper t ht) _)
        (by linarith) (neg_nonneg.mpr hyupper) (pow_nonneg (by linarith) _)
    unfold dy
    linarith [hZupper t ht, hηprod]
  have hreach : ∃ t ∈ Icc a (a + 1), u t 1 ≤ -η := by
    by_contra! hnone
    have hspeed := derivative_bound (a := a) (b := a + 1) (k := -(γ / 2))
      (by linarith) (hcy.mono (Icc_subset_Icc_right hab₁))
      (fun t ht => hdy t ⟨ht.1, ht.2.trans_le hab₁⟩)
      (fun t ht => convertDy t ⟨ht.1.le, ht.2.le.trans hab₁⟩
        (hnone t ⟨ht.1.le, ht.2.le⟩).le)
    rw [hya] at hspeed
    have := hnone (a + 1) ⟨by linarith, le_rfl⟩
    linarith
  obtain ⟨s, hs, hys⟩ := hreach
  have hsb := hs.2.trans hab₁
  have hsmall : ∀ t ∈ Ioc s b, u t 1 < -η :=
    stays_below (hcy.mono (Icc_subset_Icc_left hs.1)) (hcdy.mono (Icc_subset_Icc_left hs.1))
      (fun t ht => hdy t ⟨hs.1.trans_lt ht.1, ht.2⟩)
      (fun t ht he => (convertDy t ⟨hs.1.trans ht.1, ht.2⟩ he.ge).trans_lt (by linarith)) hys
  have hcx : ContinuousOn (fun t => u t 0) (Icc s b) :=
    (continuous_apply 0).comp_continuousOn (hc.mono (Icc_subset_Icc_left hs.1))
  have hmove := derivative_bound hsb hcx
    (fun t ht => hasDerivAt_pi.mp (hd t ⟨hs.1.trans_lt ht.1, ht.2⟩) 0)
    (k := -η) (fun t ht => (hsmall t ⟨ht.1, ht.2.le⟩).le)
  have hprod : η * (b - s) ≤ R := by
    linarith [hx b (right_mem_Icc.mpr hab), hXupper s ⟨hs.1, hsb⟩]
  have htime : b - s ≤ R / η := (le_div_iff₀ hη).2 (mul_comm η (b - s) ▸ hprod)
  linarith [hs.2]

theorem positive_return (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {a peak U R B γ η : ℝ}
    (hpeak0 : 0 < peak) (hpeakU : peak + 2 + R / η ≤ U)
    (ha : a ∈ Icc (0 : ℝ) 4) (hinit : u 0 = ![0, 1, a])
    (hxp : 0 < u peak 0) (hxpR : u peak 0 ≤ R) (hyp : u peak 1 = 0)
    (hrise : ∀ t ∈ Ico 0 peak, 0 < u t 1)
    (hnormRise : ∀ t ∈ Icc 0 peak, ‖u t‖ < B)
    (hc : ContinuousOn u (Icc 0 U))
    (hd : ∀ t ∈ Ioo 0 U, ‖u t‖ ≤ B → HasDerivAt u (positiveField q (u t)) t)
    (hR : 1 ≤ R) (hγ : 0 < γ) (hγdef : γ = 1 / (2 * R))
    (hη : 0 < η) (hηsmall : η ≤ γ / 2) (hηprod : R ^ q * η ≤ γ / 2)
    (hB₁ : R < B) (hB₂ : 1 + 8 * R < B)
    (hB₃ : 4 + R ^ (q - 1) * (1 + 8 * R) ^ 2 * U < B) :
    ∃ t ∈ Ioc peak U, u t 0 = 0 ∧ u t 1 = -1 ∧
      (∀ s ∈ Ioo 0 t, 0 < u s 0) ∧ (∀ s ∈ Ioc peak t, u s 1 < 0) ∧
      (∀ s ∈ Icc 0 t, ‖u s‖ < B) := by
  have hR0 : 0 ≤ R := by linarith
  have hdiv : 0 ≤ R / η := by positivity
  have hpeak_lt_U : peak < U := by linarith
  have hcRise := hc.mono (Icc_subset_Icc_right hpeak_lt_U.le)
  have hdRise (t : ℝ) (ht : t ∈ Ioo 0 peak) : HasDerivAt u (positiveField q (u t)) t :=
    hd t ⟨ht.1, ht.2.trans hpeak_lt_U⟩ (hnormRise t ⟨ht.1.le, ht.2.le⟩).le
  have hx0 : u 0 0 = 0 := by rw [hinit]; rfl
  have hXmono : StrictMonoOn (fun t => u t 0) (Icc (0 : ℝ) peak) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 peak) (f' := fun t => u t 1)
      ((continuous_apply 0).comp_continuousOn hcRise)
    · rw [interior_Icc]
      exact fun t ht => (hasDerivAt_pi.mp (hdRise t ht) 0).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => hrise t ⟨ht.1.le, ht.2⟩
  have hXRise (t : ℝ) (ht : t ∈ Icc 0 peak) : u t 0 ∈ Icc (0 : ℝ) R := by
    have hleft := hXmono.monotoneOn ⟨le_rfl, hpeak0.le⟩ ht ht.1
    rw [hx0] at hleft
    exact ⟨hleft, (hXmono.monotoneOn ht ⟨hpeak0.le, le_rfl⟩ ht.2).trans hxpR⟩
  have hinvPeak := positiveInvariant_eq q hq hpeak0.le hcRise hdRise
  rw [hinit] at hinvPeak
  change u peak 0 * u peak 2 - (u peak 1)^2 / 2 = 0 * a - (1 : ℝ)^2 / 2 at hinvPeak
  rw [hyp] at hinvPeak
  have hZp : u peak 2 ≤ -γ := by
    have hZneg : u peak 2 < 0 := by
      by_contra! hz
      nlinarith [mul_nonneg hxp.le hz]
    rw [hγdef, ← neg_div, le_div_iff₀ (by linarith : 0 < 2 * R)]
    nlinarith [mul_le_mul_of_nonpos_right hxpR hZneg.le]
  let test (s : ℝ) : ℝ := min (u s 0) (B - ‖u s‖)
  let last := peak + 2 + R / η
  have htestcont : ContinuousOn test (Icc peak last) := by
    have hcc := hc.mono (Icc_subset_Icc hpeak0.le hpeakU)
    dsimp [test]
    fun_prop
  have htestPeak : 0 < test peak :=
    lt_min hxp (sub_pos.mpr (hnormRise peak ⟨hpeak0.le, le_rfl⟩))
  have bounds_until (b : ℝ) (hb : b ∈ Icc peak last)
      (hbefore : ∀ s ∈ Ioo peak b, 0 < test s) (htestb : 0 ≤ test b) :
      (∀ t ∈ Ioc peak b, u t 1 < 0) ∧ b ≤ peak + 1 + R / η ∧ ‖u b‖ < B ∧
        positiveInvariant (u b) = -1 / 2 := by
    have hbU := hb.2.trans hpeakU
    have hcb := hc.mono (Icc_subset_Icc_right hbU)
    have hcAfter := hc.mono (Icc_subset_Icc hpeak0.le hbU)
    have hdAfter (s : ℝ) (hs : s ∈ Ioo peak b) : HasDerivAt u (positiveField q (u s)) s :=
      hd s ⟨hpeak0.trans hs.1, hs.2.trans_le hbU⟩
        (sub_pos.mp ((lt_min_iff.mp (hbefore s hs)).2)).le
    have hdAll (s : ℝ) (hs : s ∈ Ioo 0 b) : HasDerivAt u (positiveField q (u s)) s := by
      by_cases hs' : s ≤ peak
      · exact hd s ⟨hs.1, hs.2.trans_le hbU⟩ (hnormRise s ⟨hs.1.le, hs'⟩).le
      · exact hdAfter s ⟨lt_of_not_ge hs', hs.2⟩
    have hxAfter (s : ℝ) (hs : s ∈ Icc peak b) : 0 ≤ u s 0 := by
      rcases eq_or_lt_of_le hs.1 with hEq | hLt
      · simpa [← hEq] using hxp.le
      · rcases eq_or_lt_of_le hs.2 with rfl | hSb
        · exact htestb.trans (min_le_left _ _)
        · exact ((lt_min_iff.mp (hbefore s ⟨hLt, hSb⟩)).1).le
    have hdesc := descending_bounds q hb.1 hR hγ hη hηsmall hηprod hxpR hyp hZp
      hcAfter hdAfter hxAfter
    have hBall := phase_norm_bound q hq (hpeak0.le.trans hb.1) hR0 ha hinit hcb hdAll
      (R := R) (B := B) (by
        intro s hs
        by_cases hs' : s ≤ peak
        · exact hXRise s ⟨hs.1, hs'⟩
        · exact ⟨hxAfter s ⟨le_of_not_ge hs', hs.2⟩, hdesc.2.1 s ⟨le_of_not_ge hs', hs.2⟩⟩)
      hB₁ hB₂ (by
        have hp : 0 ≤ R ^ (q - 1) * (1 + 8 * R) ^ 2 := by positivity
        exact (add_le_add (le_refl 4) (mul_le_mul_of_nonneg_left hbU hp)).trans_lt hB₃)
    have henergy := positiveInvariant_eq q hq (hpeak0.le.trans hb.1) hcb hdAll
    rw [hinit] at henergy
    change positiveInvariant (u b) = 0 * a - (1 : ℝ)^2 / 2 at henergy
    exact ⟨hdesc.1, hdesc.2.2, hBall, by linarith⟩
  have hlast : last ∈ Icc peak last := ⟨by dsimp [last]; linarith, le_rfl⟩
  have hreach : ∃ t ∈ Icc peak last, test t ≤ 0 := by
    by_contra! hnone
    have hbound := bounds_until last hlast
      (fun s hs => hnone s ⟨hs.1.le, hs.2.le⟩) (hnone last hlast).le
    dsimp [last] at hbound
    linarith [hbound.2.1]
  obtain ⟨t, ht, ht0, htestt, hbefore⟩ := first_below htestcont htestPeak hreach
  have hbound := bounds_until t ht (fun s hs => hbefore s ⟨hs.1.le, hs.2⟩) htestt.ge
  have hxt : u t 0 = 0 := by
    have hleft : 0 ≤ u t 0 := htestt ▸ min_le_left _ _
    by_contra! hne
    have hpos : 0 < test t := lt_min (lt_of_le_of_ne hleft hne.symm)
      (sub_pos.mpr hbound.2.2.1)
    linarith
  have hyneg := hbound.1 t ⟨ht0, le_rfl⟩
  have hyPoly : (u t 1 + 1) * (u t 1 - 1) = 0 := by
    have hE := hbound.2.2.2
    unfold positiveInvariant at hE
    rw [hxt] at hE
    nlinarith
  have hyt : u t 1 = -1 := by
    rcases mul_eq_zero.mp hyPoly with hzero | hzero <;> linarith
  refine ⟨t, ⟨ht0, ht.2.trans hpeakU⟩, hxt, hyt, ?_, hbound.1, ?_⟩
  · intro s hs
    by_cases hss : s ≤ peak
    · have hlt := hXmono ⟨le_rfl, hpeak0.le⟩ ⟨hs.1.le, hss⟩ hs.1
      change u 0 0 < u s 0 at hlt
      rwa [hx0] at hlt
    · exact (lt_min_iff.mp (hbefore s ⟨le_of_not_ge hss, hs.2⟩)).1
  · intro s hs
    by_cases hss : s ≤ peak
    · exact hnormRise s ⟨hs.1, hss⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hst
      · exact hbound.2.2.1
      · exact sub_pos.mp ((lt_min_iff.mp (hbefore s ⟨le_of_not_ge hss, hst⟩)).2)

structure PositiveLobe (q : ℕ) (u : ℝ → Phase) (a T : ℝ) where
  peak : ℝ
  finish : ℝ
  peak_pos : 0 < peak
  peak_lt_finish : peak < finish
  finish_lt_T : finish < T
  initial : u 0 = ![0, 1, a]
  peak_level : u peak 1 = 0
  return_x : u finish 0 = 0
  return_y : u finish 1 = -1
  positive_x : ∀ s ∈ Ioo 0 finish, 0 < u s 0
  rising_y : ∀ s ∈ Ico 0 peak, 0 < u s 1
  falling_y : ∀ s ∈ Ioc peak finish, u s 1 < 0
  continuous : ContinuousOn u (Icc 0 finish)
  ode : ∀ s ∈ Icc 0 finish, HasDerivAt u (positiveField q (u s)) s

theorem exists_family_of_lobes (q : ℕ) (hq : 0 < q) :
    ∃ T > (0 : ℝ), ∃ u : ℝ × ℝ → Phase,
      ContinuousOn u (Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) T) ∧
      ∀ a ∈ Icc (0 : ℝ) 4, Nonempty (PositiveLobe q (fun t => u (a, t)) a T) := by
  let A : ℝ := 10 * ((q : ℝ) + 1)
  let R := 2 * A
  let γ := 1 / (2 * R)
  let η := 1 / (4 * R ^ (q + 1))
  let U := 4 * A + 2 + R / η
  let B := R + (1 + 8 * R) + (4 + R ^ (q - 1) * (1 + 8 * R)^2 * U) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 1 ≤ R := by
    dsimp [R, A]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hR0 : 0 < R := by linarith
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hReta : 0 ≤ R / η := by positivity
  have hU : 4 * A < U := by dsimp [U]; linarith
  have hT : 0 < U + 1 := by linarith
  have hcoeff : 0 ≤ R ^ (q - 1) * (1 + 8 * R)^2 * U := by
    have : 0 ≤ U := by linarith
    positivity
  have hBR : R < B := by dsimp [B]; linarith
  have hBvel : 1 + 8 * R < B := by dsimp [B]; linarith
  have hBZ : 4 + R ^ (q - 1) * (1 + 8 * R)^2 * U < B := by dsimp [B]; linarith
  have hRB : 0 < B := hR0.trans hBR
  have hηprod : R ^ q * η ≤ γ / 2 := by
    have heq : R ^ q * η = γ / 2 := by
      dsimp [η, γ]
      rw [pow_succ]
      field_simp [hR0.ne']
      norm_num
    exact heq.le
  have hηsmall : η ≤ γ / 2 :=
    (by simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hR) hη.le :
      η ≤ R ^ q * η).trans hηprod
  obtain ⟨G, hGagree, hGcompact, hGsmooth⟩ := exists_cutoff_field q hRB
  obtain ⟨flow, hFlowCont, hFlow⟩ := finiteTimeFlow G hGsmooth hGcompact 0 hT
  let init (a : ℝ) : Phase := ![0, 1, a]
  have hInit (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 4) : init a ∈ Metric.closedBall (0 : Phase) 5 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |(0 : ℝ)| ≤ 5
      norm_num
    · change |(1 : ℝ)| ≤ 5
      norm_num
    · change |a| ≤ 5
      rw [abs_of_nonneg ha.1]
      linarith [ha.2]
  let u (p : ℝ × ℝ) := flow (init p.1, p.2)
  have hContinuousInit : Continuous init := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [init]
    all_goals fun_prop
  have hu : ContinuousOn u (Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) (U + 1)) := by
    change ContinuousOn (flow ∘ fun p : ℝ × ℝ => (init p.1, p.2)) _
    apply hFlowCont.comp ((hContinuousInit.comp continuous_fst).prodMk continuous_snd).continuousOn
    intro p hp
    refine ⟨hInit p.1 hp.1, ?_⟩
    exact ⟨by linarith [hp.2.1], hp.2.2⟩
  refine ⟨U + 1, hT, u, hu, ?_⟩
  intro a ha
  let v (t : ℝ) : Phase := u (a, t)
  have hvc : ContinuousOn v (Icc (0 : ℝ) (U + 1)) := by
    change ContinuousOn (u ∘ fun t => (a, t)) _
    apply hu.comp (continuous_const.prodMk continuous_id).continuousOn
    exact fun t ht => ⟨ha, ht⟩
  have hvInit : v 0 = ![0, 1, a] := (hFlow (init a) (hInit a ha)).1
  have hvDer (t : ℝ) (ht : t ∈ Ioo (-(U + 1)) (U + 1)) (hnorm : ‖v t‖ ≤ B) :
      HasDerivAt v (positiveField q (v t)) t := by
    have hh := (hFlow (init a) (hInit a ha)).2 t ht
    have hagree := hGagree (v t) (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm)
    rw [hagree] at hh
    exact hh
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) U) (hnorm : ‖v t‖ ≤ B) :
      HasDerivAt v (positiveField q (v t)) t :=
    hvDer t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hnorm
  have hcU := hvc.mono (Icc_subset_Icc_right (by linarith : U ≤ U + 1))
  have hcA1 := hcU.mono (Icc_subset_Icc_right (by linarith : 2 * A ≤ U))
  have hcA2 := hcU.mono (Icc_subset_Icc_right hU.le)
  have hAB : A < B := by dsimp [R] at hBR; linarith
  have hAv : 1 + 8 * A < B := by dsimp [R] at hBvel; linarith
  have hAZ : 4 + A ^ (q - 1) * (1 + 8 * A)^2 * (2 * A) < B := by
    have hAR : A ≤ R := by dsimp [R]; linarith
    apply lt_of_le_of_lt _ hBZ
    gcongr
    linarith
  obtain ⟨half, hhalf, hhalfY, hhalfX, hhalfA, hbeforeY, hbeforeNorm⟩ :=
    first_rising_phase q hq (rfl : A = _) ha hvInit hcA1
      (fun t ht => hD t ⟨ht.1, by linarith [ht.2]⟩) hAB hAv hAZ
  have hR' : 4 * A / 3 ≤ R := by dsimp [R]; linarith
  have hPeakZ : 4 + R ^ (q - 1) * (1 + 8 * R)^2 * (4 * A) < B := by
    apply lt_of_le_of_lt _ hBZ
    gcongr
  obtain ⟨peak, hpeak, hyp, hxp, hxpR, hrise, hriseNorm⟩ :=
    second_rising_phase q hq hhalf ha hvInit hhalfY hhalfX hhalfA.le
      (fun t ht => (by norm_num : (0 : ℝ) < 1 / 2).trans (hbeforeY t ht)) hbeforeNorm
      hcA2 (fun t ht => hD t ⟨ht.1, ht.2.trans hU⟩) hR' hBR hBvel hPeakZ
  have hp0 : 0 < peak := hhalf.1.trans hpeak.1
  have hpU : peak + 2 + R / η ≤ U := by dsimp [U]; linarith [hpeak.2, hhalf.2]
  obtain ⟨t, ht, hxt, hyt, hpositive, hfall, hnorm⟩ :=
    positive_return q hq hp0 hpU ha hvInit hxp hxpR hyp hrise hriseNorm hcU hD hR
      hγ (rfl : γ = _) hη hηsmall hηprod hBR hBvel hBZ
  refine ⟨⟨peak, t, hp0, ht.1, by linarith [ht.2], hvInit, hyp, hxt, hyt,
    hpositive, hrise, hfall, hcU.mono (Icc_subset_Icc_right ht.2), ?_⟩⟩
  intro s hs
  exact hvDer s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ (hnorm s hs).le

theorem negative_to_the_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hzero : f a = 0) (hderiv : HasDerivAt f (-1) a) :
    ∃ t ∈ Ioo a b, f t < 0 := by
  have hconv := hderiv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
  have hneg : ∀ᶠ t in 𝓝[>] a, slope f a t < 0 :=
    hconv.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have he : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b ∧ f t < 0 := by
    filter_upwards [Ioo_mem_nhdsGT hab, hneg] with t hmem hs
    rw [slope_def_field, hzero, sub_zero, div_lt_iff₀ (sub_pos.mpr hmem.1), zero_mul] at hs
    exact ⟨hmem, hs⟩
  exact he.exists

theorem continuous_of_compact_closed_graph {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] {f : X → Y}
    (hgraph : IsClosed {p : X × Y | f p.1 = p.2}) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  let K : Set (X × Y) := {p | f p.1 = p.2} ∩ Prod.snd ⁻¹' s
  have hK : IsCompact K := (hgraph.inter (hs.preimage continuous_snd)).isCompact
  have hEq : f ⁻¹' s = Prod.fst '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hEq, hmem⟩, rfl⟩
      change f a = b at hEq
      change f a ∈ s
      rwa [hEq]
  rw [hEq]
  exact (hK.image continuous_fst).isClosed

abbrev ShotParameter := Icc (0 : ℝ) 4

noncomputable def returnTime {q : ℕ} {T : ℝ} {u : ℝ × ℝ → Phase}
    (lobes : ∀ a ∈ Icc (0 : ℝ) 4, Nonempty (PositiveLobe q (fun t => u (a, t)) a T))
    (a : ShotParameter) : Icc (0 : ℝ) T :=
  let l := Classical.choice (lobes a a.property)
  ⟨l.finish, (l.peak_pos.trans l.peak_lt_finish).le, l.finish_lt_T.le⟩

theorem returnTime_continuous {q : ℕ} {T : ℝ} {u : ℝ × ℝ → Phase}
    (hu : ContinuousOn u (Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) T))
    (lobes : ∀ a ∈ Icc (0 : ℝ) 4, Nonempty (PositiveLobe q (fun t => u (a, t)) a T)) :
    Continuous (returnTime lobes) := by
  let Time := Icc (0 : ℝ) T
  let U (p : ShotParameter × Time) : Phase := u (p.1.val, p.2.val)
  have hU : Continuous U := by
    have hpair : Continuous (fun p : ShotParameter × Time => (p.1.val, p.2.val)) := by fun_prop
    have hm : MapsTo (fun p : ShotParameter × Time => (p.1.val, p.2.val))
        univ (Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) T) :=
      fun p _ => ⟨p.1.property, p.2.property⟩
    exact continuousOn_univ.mp (hu.comp hpair.continuousOn hm)
  let K : Set (ShotParameter × Time) :=
    {p | U p 0 = 0} ∩ {p | U p 1 = -1} ∩
      ⋂ s : Time, ({p | p.2.val ≤ s.val} ∪ {p | 0 ≤ U (p.1, s) 0})
  have hK : IsClosed K := by
    refine ((isClosed_eq ((continuous_apply 0).comp hU) continuous_const).inter
      (isClosed_eq ((continuous_apply 1).comp hU) continuous_const)).inter ?_
    apply isClosed_iInter
    intro s
    exact (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const ((continuous_apply 0).comp
        (hU.comp (continuous_fst.prodMk continuous_const))))
  have hKgraph : {p : ShotParameter × Time | returnTime lobes p.1 = p.2} = K := by
    ext p
    rcases p with ⟨a, t⟩
    let l := Classical.choice (lobes a a.property)
    have hlt : 0 < l.finish := l.peak_pos.trans l.peak_lt_finish
    simp only [K, U, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_union, Prod.fst, Prod.snd]
    change returnTime lobes a = t ↔
      (u (a.val, t.val) 0 = 0 ∧ u (a.val, t.val) 1 = -1) ∧
        ∀ s : Time, t.val ≤ s.val ∨ 0 ≤ u (a.val, s.val) 0
    constructor
    · intro h
      have ht : l.finish = t.val := congrArg Subtype.val h
      refine ⟨⟨ht ▸ l.return_x, ht ▸ l.return_y⟩, ?_⟩
      intro s
      by_cases hs : t.val ≤ s.val
      · exact Or.inl hs
      · refine Or.inr ?_
        have hsf : s.val < l.finish := by rw [ht]; exact lt_of_not_ge hs
        rcases eq_or_lt_of_le s.property.1 with heq | hs0
        · rw [← heq]
          have hh := l.initial
          change u (a.val, 0) = _ at hh
          rw [hh]
          norm_num
        · exact (l.positive_x s.val ⟨hs0, hsf⟩).le
    · rintro ⟨⟨hxt, hyt⟩, hprior⟩
      apply Subtype.ext
      change l.finish = t.val
      rcases lt_trichotomy t.val l.finish with hsmall | heq | hlarge
      · exfalso
        rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
        · rw [← ht0] at hyt
          have hh := l.initial
          change u (a.val, 0) = _ at hh
          rw [hh] at hyt
          norm_num at hyt
        · exact (ne_of_gt (l.positive_x t.val ⟨ht0, hsmall⟩)) hxt
      · exact heq.symm
      · exfalso
        have hd := hasDerivAt_pi.mp (l.ode l.finish ⟨hlt.le, le_rfl⟩) 0
        change HasDerivAt (fun s => u (a.val, s) 0) (u (a.val, l.finish) 1) l.finish at hd
        rw [l.return_y] at hd
        obtain ⟨s, hs, hneg⟩ := negative_to_the_right hlarge l.return_x hd
        exact (hprior ⟨s, hlt.le.trans hs.1.le, hs.2.le.trans t.property.2⟩).elim
          (fun hle => (not_le_of_gt hs.2) hle) (fun hz => (not_le_of_gt hneg) hz)
  exact continuous_of_compact_closed_graph (hKgraph ▸ hK)

theorem nondecreasing_shifted_Z (q : ℕ) (hq : 0 < q)
    {u : ℝ → Phase} {a b k : ℝ} (hab : a ≤ b) (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (positiveField q (u t)) t)
    (hx : ∀ t ∈ Ioo a b, 0 ≤ u t 0)
    (hy : ∀ t ∈ Ioo a b, 0 ≤ u t 1 * (k - u t 1)) :
    u a 2 + k * ((u a 0) ^ q / (q : ℝ)) ≤ u b 2 + k * ((u b 0) ^ q / (q : ℝ)) := by
  let shifted (t : ℝ) : ℝ := u t 2 + k * ((u t 0) ^ q / (q : ℝ))
  have hcont : ContinuousOn shifted (Icc a b) := by
    dsimp [shifted]
    fun_prop
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt shifted (-(u t 0) ^ (q - 1) * (u t 1) ^ 2 +
        k * ((u t 0) ^ (q - 1) * u t 1)) t :=
    (hasDerivAt_pi.mp (hd t ht) 2).add ((normalized_power_derivative q hq (hd t ht)).const_mul k)
  have hneg (t : ℝ) (ht : t ∈ Ioo a b) :
      -(-(u t 0) ^ (q - 1) * (u t 1) ^ 2 + k * ((u t 0) ^ (q - 1) * u t 1)) ≤ 0 := by
    have hpos : 0 ≤ (u t 0) ^ (q - 1) * (u t 1 * (k - u t 1)) :=
      mul_nonneg (pow_nonneg (hx t ht) _) (hy t ht)
    calc
      _ = -((u t 0) ^ (q - 1) * (u t 1 * (k - u t 1))) := by ring
      _ ≤ 0 := neg_nonpos.mpr hpos
  have hh := derivative_bound hab hcont.neg (fun t ht => (hder t ht).neg) hneg
  simp only [Pi.neg_apply, zero_mul, add_zero] at hh
  exact neg_le_neg_iff.mp hh

namespace PositiveLobe

variable {q : ℕ} {u : ℝ → Phase} {a T : ℝ}

theorem finish_pos (l : PositiveLobe q u a T) : 0 < l.finish :=
  l.peak_pos.trans l.peak_lt_finish

theorem energy (l : PositiveLobe q u a T) (hq : 0 < q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) l.finish) : u s 0 * u s 2 - (u s 1)^2 / 2 = -1 / 2 := by
  have h := positiveInvariant_eq q hq hs.1
    (l.continuous.mono (Icc_subset_Icc_right hs.2))
    (fun t ht => l.ode t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
  rw [l.initial] at h
  change u s 0 * u s 2 - (u s 1)^2 / 2 = 0 * a - (1 : ℝ)^2/2 at h
  linarith

theorem peak_Z_neg (l : PositiveLobe q u a T) (hq : 0 < q) : u l.peak 2 < 0 := by
  have h := l.energy hq (s := l.peak) ⟨l.peak_pos.le, l.peak_lt_finish.le⟩
  rw [l.peak_level] at h
  by_contra! hn
  nlinarith [mul_nonneg (l.positive_x l.peak ⟨l.peak_pos, l.peak_lt_finish⟩).le hn]

theorem fall_Z_bound (l : PositiveLobe q u a T) {s : ℝ}
    (hs : s ∈ Icc l.peak l.finish) : u s 2 ≤ u l.peak 2 := by
  apply positive_Z_bound q hs.1 (l.continuous.mono (Icc_subset_Icc l.peak_pos.le hs.2))
  · exact fun t ht => l.ode t ⟨l.peak_pos.le.trans ht.1.le, ht.2.le.trans hs.2⟩
  · exact fun t ht => (l.positive_x t ⟨l.peak_pos.trans ht.1, ht.2.trans_le hs.2⟩).le

theorem fall_y_lower (l : PositiveLobe q u a T) (hq : 0 < q) {s : ℝ}
    (hs : s ∈ Ioo l.peak l.finish) : -1 ≤ u s 1 := by
  have hE := l.energy hq ⟨l.peak_pos.le.trans hs.1.le, hs.2.le⟩
  have hnonpos : u s 0 * u s 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (l.positive_x s ⟨l.peak_pos.trans hs.1, hs.2⟩).le
    ((l.fall_Z_bound ⟨hs.1.le, hs.2.le⟩).trans (l.peak_Z_neg hq).le)
  by_contra! hf
  have hsq := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1)
    (show (1 : ℝ) < -u s 1 by linarith)
  nlinarith

theorem finish_Z_neg (l : PositiveLobe q u a T) (hq : 0 < q) : u l.finish 2 < 0 :=
  (l.fall_Z_bound ⟨l.peak_lt_finish.le, le_rfl⟩).trans_lt (l.peak_Z_neg hq)

theorem rise_reaches_one {u : ℝ → Phase} (l : PositiveLobe q u 4 T) (hq : 0 < q) :
    1 < u l.peak 0 := by
  have hx0 : u 0 0 = 0 := by rw [l.initial]; rfl
  have hZ0 : u 0 2 = 4 := by rw [l.initial]; rfl
  have hQ : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc := l.continuous.mono (Icc_subset_Icc_right l.peak_lt_finish.le)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 l.peak) : HasDerivAt u (positiveField q (u t)) t :=
    l.ode t ⟨ht.1.le, ht.2.le.trans l.peak_lt_finish.le⟩
  have hx (t : ℝ) (ht : t ∈ Ioo 0 l.peak) : 0 ≤ u t 0 :=
    (l.positive_x t ⟨ht.1, ht.2.trans l.peak_lt_finish⟩).le
  by_contra! hsmall
  have hinc := increasing_X q hc hd (fun t ht => (l.rising_y t ⟨ht.1.le, ht.2⟩).le)
  have hh (t : ℝ) (ht : t ∈ Ioo 0 l.peak) : 0 ≤ u t 1 * (3 - u t 1) := by
    have hyt : 0 ≤ u t 1 := (l.rising_y t ⟨ht.1.le, ht.2⟩).le
    have hxt : u t 0 ≤ 1 :=
      (hinc ⟨ht.1.le, ht.2.le⟩ ⟨l.peak_pos.le, le_rfl⟩ ht.2.le).trans hsmall
    have hZt : u t 2 ≤ 4 := by
      rw [← hZ0]
      exact positive_Z_bound q ht.1.le (hc.mono (Icc_subset_Icc_right ht.2.le))
        (fun s hs => hd s ⟨hs.1, hs.2.trans ht.2⟩) (fun s hs => hx s ⟨hs.1, hs.2.trans ht.2⟩)
    have hE := l.energy hq ⟨ht.1.le, ht.2.le.trans l.peak_lt_finish.le⟩
    have hprod : u t 0 * u t 2 ≤ 4 :=
      (mul_le_mul_of_nonneg_left hZt (hx t ht)).trans
        (by simpa using mul_le_mul_of_nonneg_right hxt (by norm_num : (0 : ℝ) ≤ 4))
    have hyUpper : u t 1 ≤ 3 := by
      by_contra! hn
      have hsq := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 3) hn
      nlinarith
    exact mul_nonneg hyt (sub_nonneg.mpr hyUpper)
  have h := nondecreasing_shifted_Z q hq l.peak_pos.le hc hd hx (k := 3) hh
  rw [hx0, hZ0, zero_pow hq.ne', zero_div, mul_zero, add_zero] at h
  have hxp := (l.positive_x l.peak ⟨l.peak_pos, l.peak_lt_finish⟩).le
  have hpow : (u l.peak 0)^q ≤ 1 :=
    (pow_le_pow_left₀ hxp hsmall q).trans (by simp)
  have hdiv : (u l.peak 0)^q / (q : ℝ) ≤ 1 :=
    (div_le_one (by linarith : 0 < (q : ℝ))).2 (hpow.trans hQ)
  linarith [l.peak_Z_neg hq]

theorem finish_Z_large {u : ℝ → Phase} (l : PositiveLobe q u 4 T) (hq : 0 < q) :
    0 < 4 + u l.finish 2 := by
  have hx := l.rise_reaches_one hq
  have hcFall : ContinuousOn (fun s => u s 0) (Icc l.peak l.finish) :=
    (continuous_apply 0).comp_continuousOn (l.continuous.mono (Icc_subset_Icc_left l.peak_pos.le))
  obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc' l.peak_lt_finish.le hcFall
    (show (1 : ℝ) ∈ Icc (u l.finish 0) (u l.peak 0) by rw [l.return_x]; exact ⟨by norm_num, hx.le⟩)
  have hs0 : 0 < s := l.peak_pos.trans_le hs.1
  have hZs : -(1 / 2 : ℝ) ≤ u s 2 := by
    have hE := l.energy hq ⟨hs0.le, hs.2⟩
    change u s 0 = 1 at hxs
    rw [hxs, one_mul] at hE
    nlinarith [sq_nonneg (u s 1)]
  have hShift := nondecreasing_shifted_Z q hq hs.2
    (l.continuous.mono (Icc_subset_Icc_left hs0.le))
    (fun t ht => l.ode t ⟨hs0.le.trans ht.1.le, ht.2.le⟩)
    (fun t ht => (l.positive_x t ⟨hs0.trans ht.1, ht.2⟩).le)
    (k := -1) (fun t ht => mul_nonneg_of_nonpos_of_nonpos
      (l.falling_y t ⟨hs.1.trans_lt ht.1, ht.2.le⟩).le
      (sub_nonpos.mpr (l.fall_y_lower hq ⟨hs.1.trans_lt ht.1, ht.2⟩)))
  change u s 0 = 1 at hxs
  rw [hxs, l.return_x, one_pow, zero_pow hq.ne', zero_div, mul_zero, add_zero] at hShift
  have hQ : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdiv : (1 : ℝ) / (q : ℝ) ≤ 1 :=
    (div_le_one (by linarith : 0 < (q : ℝ))).2 hQ
  linarith

end PositiveLobe

theorem exists_symmetric_lobe (q : ℕ) (hq : 0 < q) :
    ∃ (a T : ℝ) (u : ℝ → Phase) (l : PositiveLobe q u a T), u l.finish 2 = -a := by
  obtain ⟨T, _, u, hu, lobes⟩ := exists_family_of_lobes q hq
  let : PreconnectedSpace ShotParameter := Subtype.preconnectedSpace isPreconnected_Icc
  let score (a : ShotParameter) : ℝ := a.val + u (a.val, (returnTime lobes a).val) 2
  have hcoord : Continuous (fun a : ShotParameter => (a.val, (returnTime lobes a).val)) :=
    continuous_subtype_val.prodMk (continuous_subtype_val.comp (returnTime_continuous hu lobes))
  have hm : MapsTo (fun a : ShotParameter => (a.val, (returnTime lobes a).val)) univ
      (Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) T) :=
    fun a _ => ⟨a.property, (returnTime lobes a).property⟩
  have hscore : Continuous score := continuous_subtype_val.add <|
    (continuous_apply 2).comp (continuousOn_univ.mp (hu.comp hcoord.continuousOn hm))
  let a₀ : ShotParameter := ⟨0, by norm_num⟩
  let a₄ : ShotParameter := ⟨4, by norm_num⟩
  have hneg : score a₀ < 0 := by
    let l := Classical.choice (lobes a₀ a₀.property)
    have hn := l.finish_Z_neg hq
    change 0 + u (0, l.finish) 2 < 0
    simpa using hn
  have hpos : 0 < score a₄ := by
    let l := Classical.choice (lobes a₄ a₄.property)
    exact l.finish_Z_large hq
  obtain ⟨a, ha⟩ := intermediate_value_univ a₀ a₄ hscore ⟨hneg.le, hpos.le⟩
  let l := Classical.choice (lobes a a.property)
  refine ⟨a.val, T, (fun t => u (a.val, t)), l, ?_⟩
  change a.val + u (a.val, l.finish) 2 = 0 at ha
  change u (a.val, l.finish) 2 = -a.val
  linarith

theorem physicalCoordinates_continuous (q : ℕ) : Continuous (physicalCoordinates q) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [physicalCoordinates]
  all_goals fun_prop

noncomputable def physicalVelocity (q : ℕ) (p : Phase) : Phase :=
  ![p 1, p 2 - (p 0)^q * p 1,
    -(p 0)^q * (p 2 - (p 0)^q * p 1) - (q + 1 : ℝ) * (p 0)^(q-1) * (p 1)^2]

theorem physicalVelocity_continuous (q : ℕ) : Continuous (physicalVelocity q) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [physicalVelocity]
  all_goals fun_prop

theorem field_positive_eq (q : ℕ) (hq : 0 < q) (p : Phase) (hp : 0 < p 0) :
    field q (physicalCoordinates q p) = physicalVelocity q p := by
  have hpow : (p 0)^q / p 0 = (p 0)^(q - 1) := by
    apply (div_eq_iff (ne_of_gt hp)).2
    rw [← pow_succ, Nat.sub_add_cancel hq]
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -|p 0|^q * (p 2 - (p 0)^q * p 1) -
      (q + 1 : ℝ) * (|p 0|^q / p 0) * (p 1)^2 =
      -(p 0)^q * (p 2 - (p 0)^q * p 1) - (q + 1 : ℝ) * (p 0)^(q-1) * (p 1)^2
    rw [abs_of_pos hp, hpow]

theorem physicalCoordinates_hasDerivAt (q : ℕ)
    {u : ℝ → Phase} {t : ℝ} (hu : HasDerivAt u (positiveField q (u t)) t) :
    HasDerivAt (fun s => physicalCoordinates q (u s)) (physicalVelocity q (u t)) t := by
  have hx := hasDerivAt_pi.mp hu 0
  have hy := hasDerivAt_pi.mp hu 1
  have hZ := hasDerivAt_pi.mp hu 2
  change HasDerivAt (fun s => u s 0) (u t 1) t at hx
  change HasDerivAt (fun s => u s 1) (u t 2 - (u t 0) ^ q * u t 1) t at hy
  change HasDerivAt (fun s => u s 2) (-(u t 0) ^ (q - 1) * (u t 1) ^ 2) t at hZ
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · change HasDerivAt (fun s => u s 2 - (u s 0) ^ q * u s 1)
      (-(u t 0) ^ q * (u t 2 - (u t 0) ^ q * u t 1) -
        (q + 1 : ℝ) * (u t 0) ^ (q - 1) * (u t 1) ^ 2) t
    have hder := hZ.sub ((hx.pow q).mul hy)
    change HasDerivAt (fun s => u s 2 - (u s 0) ^ q * u s 1)
      (-(u t 0) ^ (q - 1) * (u t 1) ^ 2 -
        ((q : ℝ) * (u t 0) ^ (q - 1) * u t 1 * u t 1 +
          (u t 0) ^ q * (u t 2 - (u t 0) ^ q * u t 1))) t at hder
    convert hder using 1
    ring

namespace PositiveLobe

variable {q : ℕ} {u : ℝ → Phase} {a T : ℝ}

theorem physical_integral (l : PositiveLobe q u a T) (hq : 0 < q)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ l.finish) :
    let p := fun x => physicalCoordinates q (u x)
    IntervalIntegrable (fun x => field q (p x)) volume s t ∧
      (∫ x in s..t, field q (p x)) = p t - p s := by
  dsimp
  have hu : ContinuousOn u (Icc s t) := l.continuous.mono (Icc_subset_Icc hs ht)
  have hvol : IntervalIntegrable (physicalVelocity q ∘ u) volume s t :=
    ((physicalVelocity_continuous q).comp_continuousOn hu).intervalIntegrable_of_Icc hst
  have heq : EqOn (physicalVelocity q ∘ u) (fun x => field q (physicalCoordinates q (u x)))
      (Ioo s t) :=
    fun x hx => (field_positive_eq q hq (u x)
      (l.positive_x x ⟨hs.trans_lt hx.1, hx.2.trans_le ht⟩)).symm
  refine ⟨hvol.congr_uIoo ((uIoo_of_le hst).symm ▸ heq), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hst heq.symm]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    ((physicalCoordinates_continuous q).comp_continuousOn hu)
    (fun x hx => physicalCoordinates_hasDerivAt q (l.ode x ⟨hs.trans hx.1.le, hx.2.le.trans ht⟩))
    hvol

theorem physical_endpoints (l : PositiveLobe q u a T)
    (hq : 0 < q) (hz : u l.finish 2 = -a) :
    physicalCoordinates q (u l.finish) = -physicalCoordinates q (u 0) := by
  have hzero : u 0 0 = 0 := by rw [l.initial]; rfl
  have hone : u 0 1 = 1 := by rw [l.initial]; rfl
  have hza : u 0 2 = a := by rw [l.initial]; rfl
  funext i
  fin_cases i
  · change u l.finish 0 = -u 0 0
    rw [l.return_x, hzero, neg_zero]
  · change u l.finish 1 = -u 0 1
    rw [l.return_y, hone]
  · change u l.finish 2 - (u l.finish 0)^q * u l.finish 1 =
      -(u 0 2 - (u 0 0)^q * u 0 1)
    simp [hz, l.return_x, hzero, hza, zero_pow hq.ne']

end PositiveLobe

theorem field_neg (q : ℕ) (p : Phase) : field q (-p) = -field q p := by
  funext i
  fin_cases i <;> simp [field, div_neg] <;> ring

theorem periodicTrajectory_of_prefix (q : ℕ) {P : ℝ → Phase} {D : ℝ}
    (hD : 0 < D) (hcont : Continuous P) (hper : Function.Periodic P D)
    (hint : IntervalIntegrable (fun t => field q (P t)) volume 0 D)
    (hprefix : ∀ t ∈ Icc (0 : ℝ) D,
      (∫ s in 0..t, field q (P s)) = P t - P 0) :
    IsTrajectory q P := by
  let F (t : ℝ) := field q (P t)
  have hFper : Function.Periodic F D := fun t => congrArg (field q) (hper t)
  have hfull := hFper.intervalIntegrable₀ hD.ne' hint
  let primitive (t : ℝ) : Phase := ∫ s in 0..t, F s
  have hzero : (∫ s in 0..D, F s) = 0 := by
    have hh := hprefix D ⟨hD.le, le_rfl⟩
    have hp := hper 0
    rw [zero_add] at hp
    rw [hh, hp, sub_self]
  have hPrimPer : Function.Periodic primitive D := by
    intro t
    change (∫ s in 0..(t + D), F s) = ∫ s in 0..t, F s
    rw [hFper.intervalIntegral_add_eq_add 0 t hfull, zero_add, hzero, add_zero]
  have hpt (t : ℝ) : primitive t = P t - P 0 := by
    let t' := toIcoMod hD 0 t
    let k := toIcoDiv hD 0 t
    have hrep : t' + k • D = t := toIcoMod_add_toIcoDiv_zsmul hD 0 t
    have ht' : t' ∈ Icc (0 : ℝ) D := Ico_subset_Icc_self (toIcoMod_mem_Ico' hD t)
    rw [← hrep, (hPrimPer.zsmul k) t', (hper.zsmul k) t']
    exact hprefix t' ht'
  refine ⟨hcont, hfull, ?_⟩
  intro a b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hfull 0 a) (hfull a b)
  have hp₁ := hpt a
  have hp₂ := hpt b
  change (∫ s in 0..a, F s) = P a - P 0 at hp₁
  change (∫ s in 0..b, F s) = P b - P 0 at hp₂
  rw [hp₁, hp₂] at hadd
  change P b = P a + ∫ s in a..b, F s
  calc
    P b = (P b - P 0) + P 0 := by abel
    _ = (P a - P 0 + ∫ s in a..b, F s) + P 0 := congrArg (fun v => v + P 0) hadd.symm
    _ = P a + ∫ s in a..b, F s := by abel

theorem invariant_neg (q : ℕ) (p : Phase) : invariant q (-p) = invariant q p := by
  simp only [invariant, Pi.neg_apply, abs_neg]
  ring

namespace PositiveLobe

variable {q : ℕ} {u : ℝ → Phase} {a T : ℝ}

theorem X_nonneg (l : PositiveLobe q u a T) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) l.finish) : 0 ≤ u s 0 := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0, l.initial]
    change (0 : ℝ) ≤ 0
    exact le_rfl
  rcases eq_or_lt_of_le hs.2 with hf | hf
  · simp [hf, l.return_x]
  · exact (l.positive_x s ⟨h0, hf⟩).le

theorem physical_invariant (l : PositiveLobe q u a T) (hq : 0 < q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) l.finish) :
    invariant q (physicalCoordinates q (u s)) = -(1 / 2 : ℝ) := by
  change u s 0 * (u s 2 - (u s 0)^q * u s 1) - (u s 1)^2/2 +
    u s 0 * |u s 0|^q * u s 1 = _
  rw [abs_of_nonneg (l.X_nonneg hs)]
  linarith [l.energy hq hs]

theorem physical_injective (l : PositiveLobe q u a T) :
    InjOn (fun t => physicalCoordinates q (u t)) (Icc (0 : ℝ) l.finish) := by
  have hInc : StrictMonoOn (fun t => u t 0) (Icc (0 : ℝ) l.peak) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 l.peak) (f' := fun t => u t 1)
      ((continuous_apply 0).comp_continuousOn (l.continuous.mono
        (Icc_subset_Icc_right l.peak_lt_finish.le)))
    · rw [interior_Icc]
      exact fun t ht => (hasDerivAt_pi.mp
        (l.ode t ⟨ht.1.le, ht.2.le.trans l.peak_lt_finish.le⟩) 0).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => l.rising_y t ⟨ht.1.le, ht.2⟩
  have hDec : StrictAntiOn (fun t => u t 0) (Icc l.peak l.finish) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc l.peak l.finish) (f' := fun t => u t 1)
      ((continuous_apply 0).comp_continuousOn (l.continuous.mono
        (Icc_subset_Icc_left l.peak_pos.le)))
    · rw [interior_Icc]
      exact fun t ht => (hasDerivAt_pi.mp
        (l.ode t ⟨l.peak_pos.le.trans ht.1.le, ht.2.le⟩) 0).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => l.falling_y t ⟨ht.1, ht.2.le⟩
  have hdifferent (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) l.finish)
      (ht : t ∈ Icc (0 : ℝ) l.finish) (hst : s < t) :
      physicalCoordinates q (u s) ≠ physicalCoordinates q (u t) := by
    intro h
    have hX : u s 0 = u t 0 := congrFun h 0
    have hY : u s 1 = u t 1 := congrFun h 1
    by_cases htStep : t ≤ l.peak
    · exact (ne_of_lt (hInc ⟨hs.1, hst.le.trans htStep⟩ ⟨ht.1, htStep⟩ hst)) hX
    by_cases hsStep : l.peak ≤ s
    · exact (ne_of_gt (hDec ⟨hsStep, hs.2⟩ ⟨hsStep.trans hst.le, ht.2⟩ hst)) hX
    have hys := l.rising_y s ⟨hs.1, lt_of_not_ge hsStep⟩
    have hyt := l.falling_y t ⟨lt_of_not_ge htStep, ht.2⟩
    linarith
  intro s hs t ht h
  rcases lt_trichotomy s t with hst | hst | hst
  · exact (hdifferent s t hs ht hst h).elim
  · exact hst
  · exact (hdifferent t s ht hs hst h.symm).elim

end PositiveLobe

structure BaseOrbit (q : ℕ) where
  duration : ℝ
  duration_pos : 0 < duration
  phase : PhaseCircle → Phase
  embedding : Topology.IsEmbedding phase
  invariant_eq : ∀ θ, invariant q (phase θ) = -(1 / 2 : ℝ)
  trajectory : IsTrajectory q (fun t => phase (↑(t / duration : ℝ) : PhaseCircle))

theorem exists_baseOrbit (q : ℕ) (hq : 0 < q) : Nonempty (BaseOrbit q) := by
  obtain ⟨a, T, u, l, hZ⟩ := exists_symmetric_lobe q hq
  let τ := l.finish
  let D := 2 * τ
  have hτ : 0 < τ := l.finish_pos
  have hD : 0 < D := by dsimp [D]; positivity
  have hτD : τ < D := by dsimp [D]; linarith
  let p (t : ℝ) := physicalCoordinates q (u t)
  have hpc : ContinuousOn p (Icc 0 τ) :=
    (physicalCoordinates_continuous q).comp_continuousOn l.continuous
  have hpEnd : p τ = -p 0 := l.physical_endpoints hq hZ
  let clamped (t : ℝ) := max 0 (min τ t)
  have hclamp (t : ℝ) : clamped t ∈ Icc 0 τ :=
    ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩
  have hclamp_id (t : ℝ) (ht : t ∈ Icc 0 τ) : clamped t = t :=
    by simp [clamped, ht.1, ht.2]
  let extend (t : ℝ) := p (clamped t)
  have hextc : Continuous extend := by
    change Continuous (p ∘ clamped)
    exact continuousOn_univ.mp (hpc.comp (by dsimp [clamped]; fun_prop) (fun t _ => hclamp t))
  have hext (t : ℝ) (ht : t ∈ Icc 0 τ) : extend t = p t := by
    dsimp [extend]
    rw [hclamp_id t ht]
  let double (t : ℝ) := if t ≤ τ then extend t else -extend (t - τ)
  have hdouble : Continuous double := by
    apply hextc.if_le (hextc.comp (continuous_id.sub continuous_const)).neg
      continuous_id continuous_const
    intro t ht
    change t = τ at ht
    subst t
    change extend τ = -extend (τ - τ)
    rw [sub_self, hext τ ⟨hτ.le, le_rfl⟩, hext 0 ⟨le_rfl, hτ.le⟩]
    exact hpEnd
  have hfirst (t : ℝ) (ht : t ∈ Icc 0 τ) : double t = p t := by
    simp [double, ht.2, hext t ht]
  have hsecond (t : ℝ) (ht : t ∈ Icc τ D) : double t = -p (t - τ) := by
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · rw [← heq, sub_self, hfirst τ ⟨hτ.le, le_rfl⟩]
      exact hpEnd
    · have hm : t - τ ∈ Icc 0 τ := ⟨sub_nonneg.mpr hlt.le,
        by have ht' := ht.2; dsimp [D] at ht'; linarith⟩
      simp [double, not_le.mpr hlt, hext _ hm]
  have hdoubleEnd : double D = double 0 := by
    rw [hsecond D ⟨hτD.le, le_rfl⟩, hfirst 0 ⟨le_rfl, hτ.le⟩,
      (by dsimp [D]; ring : D - τ = τ), hpEnd, neg_neg]
  have hdoubleInj : InjOn double (Ico 0 D) := by
    intro s hs t ht h
    have hlobe := l.physical_injective
    by_cases hsa : s ≤ τ
    · by_cases hta : t ≤ τ
      · apply hlobe ⟨hs.1, hsa⟩ ⟨ht.1, hta⟩
        rwa [hfirst s ⟨hs.1, hsa⟩, hfirst t ⟨ht.1, hta⟩] at h
      · rw [hfirst s ⟨hs.1, hsa⟩, hsecond t ⟨le_of_not_ge hta, ht.2.le⟩] at h
        have hh : u s 0 = -u (t - τ) 0 := congrFun h 0
        have hp : 0 < u (t - τ) 0 := l.positive_x _ ⟨sub_pos.mpr (lt_of_not_ge hta),
          by have ht' := ht.2; dsimp [D] at ht'; linarith⟩
        linarith [l.X_nonneg ⟨hs.1, hsa⟩]
    · by_cases hta : t ≤ τ
      · rw [hsecond s ⟨le_of_not_ge hsa, hs.2.le⟩, hfirst t ⟨ht.1, hta⟩] at h
        have hh : -u (s - τ) 0 = u t 0 := congrFun h 0
        have hp : 0 < u (s - τ) 0 := l.positive_x _ ⟨sub_pos.mpr (lt_of_not_ge hsa),
          by have hs' := hs.2; dsimp [D] at hs'; linarith⟩
        linarith [l.X_nonneg ⟨ht.1, hta⟩]
      · rw [hsecond s ⟨le_of_not_ge hsa, hs.2.le⟩,
            hsecond t ⟨le_of_not_ge hta, ht.2.le⟩] at h
        have hs' : s - τ ∈ Icc 0 τ := ⟨sub_nonneg.mpr (le_of_not_ge hsa),
          by have hh := hs.2; dsimp [D] at hh; linarith⟩
        have ht' : t - τ ∈ Icc 0 τ := ⟨sub_nonneg.mpr (le_of_not_ge hta),
          by have hh := ht.2; dsimp [D] at hh; linarith⟩
        have hsub := hlobe hs' ht' (neg_injective h)
        linarith
  let G (s : ℝ) := double (D * s)
  have hGc : Continuous G := hdouble.comp (continuous_const.mul continuous_id)
  have hGend : G 0 = G 1 := by simpa [G] using hdoubleEnd.symm
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let b : PhaseCircle → Phase := AddCircle.liftIco (1 : ℝ) 0 G
  have hbcont : Continuous b := AddCircle.liftIco_zero_continuous hGend hGc.continuousOn
  have hbIco (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : b (↑s : PhaseCircle) = G s :=
    AddCircle.liftIco_zero_coe_apply hs
  let rep (ω : PhaseCircle) := (AddCircle.equivIco (1 : ℝ) 0 ω).val
  have hrepmem (ω : PhaseCircle) : rep ω ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 ω).property
  have hrep (ω : PhaseCircle) : ((rep ω : ℝ) : PhaseCircle) = ω := AddCircle.coe_equivIco
  have hscaled (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : D * s ∈ Ico (0 : ℝ) D :=
    ⟨mul_nonneg hD.le hs.1, by simpa using mul_lt_mul_of_pos_left hs.2 hD⟩
  have hbInj : Function.Injective b := by
    intro ω φ heq
    have hEq : double (D * rep ω) = double (D * rep φ) := calc
      double (D * rep ω) = b (↑(rep ω) : PhaseCircle) := (hbIco _ (hrepmem ω)).symm
      _ = b (↑(rep φ) : PhaseCircle) := by rw [hrep, hrep]; exact heq
      _ = double (D * rep φ) := hbIco _ (hrepmem φ)
    have hp := hdoubleInj (hscaled _ (hrepmem ω)) (hscaled _ (hrepmem φ)) hEq
    have hrepEq : rep ω = rep φ := mul_left_cancel₀ hD.ne' hp
    rw [← hrep ω, ← hrep φ, hrepEq]
  have hInv (ω : PhaseCircle) : invariant q (b ω) = -(1 / 2 : ℝ) := by
    have ht := hscaled _ (hrepmem ω)
    have he : b ω = double (D * rep ω) :=
      (congrArg b (hrep ω).symm).trans (hbIco _ (hrepmem ω))
    rw [he]
    by_cases hsplit : D * rep ω ≤ τ
    · rw [hfirst _ ⟨ht.1, hsplit⟩]
      exact l.physical_invariant hq ⟨ht.1, hsplit⟩
    · rw [hsecond _ ⟨le_of_not_ge hsplit, ht.2.le⟩, invariant_neg]
      exact l.physical_invariant hq ⟨sub_nonneg.mpr (le_of_not_ge hsplit),
        by have hh := ht.2; dsimp [D] at hh; linarith⟩
  let P (t : ℝ) := b (↑(t / D : ℝ) : PhaseCircle)
  have hPcont : Continuous P := hbcont.comp ((AddCircle.continuous_mk' _).comp (by fun_prop))
  have hPper : Function.Periodic P D := by
    intro t
    have hquot : (t + D) / D = t / D + 1 := by field_simp
    change b (↑((t + D) / D : ℝ) : PhaseCircle) = b (↑(t / D : ℝ) : PhaseCircle)
    rw [hquot, AddCircle.coe_add_period]
  have hPform (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D) : P t = double t := by
    rcases eq_or_lt_of_le ht.2 with hEq | hLt
    · subst t
      have hAdd : ((1 : ℝ) : PhaseCircle) = ((0 : ℝ) : PhaseCircle) := by
        simpa using (AddCircle.coe_add_period (1 : ℝ) (0 : ℝ))
      change b (↑(D / D : ℝ) : PhaseCircle) = double D
      rw [div_self hD.ne', hAdd, hbIco 0 ⟨le_rfl, zero_lt_one⟩]
      simpa [G] using hdoubleEnd.symm
    · have hIn : t / D ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hD.le, (div_lt_one hD).2 hLt⟩
      change b (↑(t / D : ℝ) : PhaseCircle) = double t
      rw [hbIco (t / D) hIn]
      dsimp [G]
      congr 1
      field_simp
  have hPfirst (t : ℝ) (ht : t ∈ Icc 0 τ) : P t = p t :=
    (hPform t ⟨ht.1, ht.2.trans hτD.le⟩).trans (hfirst t ht)
  have hPsecond (t : ℝ) (ht : t ∈ Icc τ D) : P t = -p (t - τ) :=
    (hPform t ⟨hτ.le.trans ht.1, ht.2⟩).trans (hsecond t ht)
  let F (t : ℝ) := field q (P t)
  have hPprefix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D) :
      IntervalIntegrable F volume 0 t ∧ (∫ s in 0..t, F s) = P t - P 0 := by
    have firstPart (s : ℝ) (hs : s ∈ Icc 0 τ) :
        IntervalIntegrable F volume 0 s ∧ (∫ v in 0..s, F v) = P s - P 0 := by
      have hh := l.physical_integral hq (s := 0) (t := s) le_rfl hs.1 hs.2
      change IntervalIntegrable (fun t => field q (p t)) volume 0 s ∧
        (∫ v in 0..s, field q (p v)) = p s - p 0 at hh
      have he : EqOn (fun t => field q (p t)) F (Ioo 0 s) := by
        intro v hv
        dsimp [F]
        rw [hPfirst v ⟨hv.1.le, hv.2.le.trans hs.2⟩]
      refine ⟨hh.1.congr_uIoo ((uIoo_of_le hs.1).symm ▸ he), ?_⟩
      rw [intervalIntegral.integral_congr_Ioo_of_le hs.1 he.symm,
        hPfirst s hs, hPfirst 0 ⟨le_rfl, hτ.le⟩]
      exact hh.2
    by_cases hBefore : t ≤ τ
    · exact firstPart t ⟨ht.1, hBefore⟩
    have htτ : τ ≤ t := le_of_not_ge hBefore
    have ht1 : 0 ≤ t - τ := sub_nonneg.mpr htτ
    have ht2 : t - τ ≤ τ := by have hh := ht.2; dsimp [D] at hh; linarith
    have hArc := l.physical_integral hq (s := 0) (t := t - τ) le_rfl ht1 ht2
    change IntervalIntegrable (fun x => field q (p x)) volume 0 (t - τ) ∧
      (∫ x in 0..(t - τ), field q (p x)) = p (t - τ) - p 0 at hArc
    have hnegInt : IntervalIntegrable (fun x => -field q (p (x - τ))) volume τ t := by
      simpa using hArc.1.neg.comp_sub_right τ
    have hNegEq : EqOn (fun x => -field q (p (x - τ))) F (Ioo τ t) := by
      intro x hx
      dsimp [F]
      rw [hPsecond x ⟨hx.1.le, hx.2.le.trans ht.2⟩, field_neg]
    have hEndInt := hnegInt.congr_uIoo ((uIoo_of_le htτ).symm ▸ hNegEq)
    have hFirstInt := firstPart τ ⟨hτ.le, le_rfl⟩
    refine ⟨hFirstInt.1.trans hEndInt, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hFirstInt.1 hEndInt, hFirstInt.2,
      intervalIntegral.integral_congr_Ioo_of_le htτ hNegEq.symm,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_right (f := fun x => field q (p x))
        (a := τ) (b := t) τ,
      sub_self, hArc.2, hPsecond τ ⟨le_rfl, hτD.le⟩, hPsecond t ⟨htτ, ht.2⟩, sub_self]
    abel
  refine ⟨⟨D, hD, b, (hbcont.isClosedEmbedding hbInj).isEmbedding, hInv, ?_⟩⟩
  exact periodicTrajectory_of_prefix q hD hPcont hPper
    (hPprefix D ⟨hD.le, le_rfl⟩).1 (fun t ht => (hPprefix t ht).2)

noncomputable def weights (q : ℕ) (r : ℝ) : Phase :=
  ![r, r ^ (q + 1), r ^ (2 * q + 1)]

noncomputable def dilation (q : ℕ) (r : ℝ) : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun i => weights q r i • ContinuousLinearMap.proj i

@[simp]
theorem dilation_apply (q : ℕ) (r : ℝ) (p : Phase) (i : Fin 3) :
    dilation q r p i = weights q r i * p i := rfl

theorem field_dilation (q : ℕ) {r : ℝ} (hr : 0 < r) (p : Phase) :
    field q (dilation q r p) = (r ^ q : ℝ) • dilation q r (field q p) := by
  have hr₂ : r ^ (2 * q + 1) = r ^ q * r ^ q * r := by
    rw [two_mul, pow_succ, pow_add]
  have hr₁ : r ^ (q + 1) = r ^ q * r := pow_succ r q
  have hweight₀ : weights q r 0 = r := rfl
  have hweight₁ : weights q r 1 = r ^ q * r := hr₁
  have hweight₂ : weights q r 2 = r ^ q * r ^ q * r := hr₂
  funext i
  fin_cases i
  · change dilation q r p 1 = (r ^ q : ℝ) * dilation q r (field q p) 0
    simp only [dilation_apply, hweight₀, hweight₁]
    change r ^ q * r * p 1 = r ^ q * (r * p 1)
    ring
  · change dilation q r p 2 = (r ^ q : ℝ) * dilation q r (field q p) 1
    simp only [dilation_apply, hweight₁, hweight₂]
    change r ^ q * r ^ q * r * p 2 = r ^ q * (r ^ q * r * p 2)
    ring
  · change -|dilation q r p 0| ^ q * dilation q r p 2 -
      (q + 1 : ℝ) * (|dilation q r p 0| ^ q / dilation q r p 0) * (dilation q r p 1) ^ 2 =
      r ^ q * dilation q r (field q p) 2
    simp only [dilation_apply, hweight₀, hweight₁, hweight₂, abs_mul, abs_of_pos hr]
    rw [mul_pow]
    change -(r^q * |p 0|^q) * (r^q * r^q * r * p 2) -
      (q + 1 : ℝ) * ((r^q * |p 0|^q) / (r * p 0)) * (r^q * r * p 1)^2 =
      r^q * (r^q * r^q * r * (-|p 0|^q * p 2 -
        (q + 1 : ℝ) * (|p 0|^q / p 0) * (p 1)^2))
    by_cases hp : p 0 = 0
    · simp [hp] <;> ring
    · field_simp [hr.ne', hp]

theorem invariant_dilation (q : ℕ) {r : ℝ} (hr : 0 < r) (p : Phase) :
    invariant q (dilation q r p) = r ^ (2 * q + 2) * invariant q p := by
  have hr₂ : r ^ (2 * q + 1) = r ^ q * r ^ q * r := by
    rw [two_mul, pow_succ, pow_add]
  have hr₁ : r ^ (q + 1) = r ^ q * r := pow_succ r q
  have hweight₀ : weights q r 0 = r := rfl
  have hweight₁ : weights q r 1 = r ^ q * r := hr₁
  have hweight₂ : weights q r 2 = r ^ q * r ^ q * r := hr₂
  have hr₃ : r ^ (2 * q + 2) = r ^ q * r ^ q * r ^ 2 := by
    rw [two_mul, pow_add, pow_add]
  simp only [invariant, dilation_apply, hweight₀, hweight₁, hweight₂, abs_mul, abs_of_pos hr,
    mul_pow, hr₃]
  ring

theorem dilation_continuous (q : ℕ) : Continuous
    (fun p : ℝ × Phase => dilation q p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [dilation_apply, weights]
  all_goals fun_prop

theorem dilation_cancel (q : ℕ) {r : ℝ} (hr : r ≠ 0) (p : Phase) :
    dilation q r⁻¹ (dilation q r p) = p := by
  funext i
  simp only [dilation_apply, ← mul_assoc]
  suffices weights q r⁻¹ i * weights q r i = 1 by rw [this, one_mul]
  fin_cases i
  · exact inv_mul_cancel₀ hr
  · change (r⁻¹)^(q+1) * r^(q+1) = 1
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr)]
  · change (r⁻¹)^(2*q+1) * r^(2*q+1) = 1
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr)]

theorem dilatedTrajectory (q : ℕ) {P : ℝ → Phase}
    (hP : IsTrajectory q P) {r : ℝ} (hr : 0 < r) :
    IsTrajectory q (fun t => dilation q r (P (r^q * t))) := by
  let F (t : ℝ) := field q (P t)
  let k := r^q
  let L := dilation q r
  have hk : 0 < k := pow_pos hr _
  have hcont : Continuous (fun t => L (P (k * t))) :=
    L.continuous.comp (hP.1.comp (continuous_const.mul continuous_id))
  have hi (a b : ℝ) : IntervalIntegrable (fun t => F (k * t)) volume a b := by
    have hFinite := (hP.2.1 (k*a) (k*b)).comp_mul_left (c := k)
    simpa only [mul_div_cancel_left₀ _ hk.ne'] using hFinite
  have hLi (a b : ℝ) : IntervalIntegrable (fun t => L (F (k*t))) volume a b :=
    ⟨L.integrable_comp (hi a b).1, L.integrable_comp (hi a b).2⟩
  have hF (t : ℝ) : field q (L (P (k * t))) = k • L (F (k*t)) := field_dilation q hr _
  refine ⟨hcont, ?_, ?_⟩
  · intro a b
    change IntervalIntegrable (fun t => field q (L (P (k*t)))) volume a b
    simp_rw [hF]
    exact (hLi a b).smul k
  · intro a b
    change L (P (k*b)) = L (P (k*a)) + ∫ t in a..b, field q (L (P (k*t)))
    simp_rw [hF]
    rw [intervalIntegral.integral_smul, L.intervalIntegral_comp_comm (hi a b),
      ← L.map_smul, intervalIntegral.smul_integral_comp_mul_left, ← L.map_add]
    exact congrArg L (hP.2.2 (k*a) (k*b))

theorem cylinder_from_base (q : ℕ) (o : BaseOrbit q) :
    ∃ (c : PhaseCircle × Radius → Phase) (T : Radius → ℝ), Topology.IsEmbedding c ∧
      ∀ r : Radius, 0 < T r ∧ IsTrajectory q (leaf c T r) := by
  let c (θr : PhaseCircle × Radius) := dilation q θr.2.val (o.phase θr.1)
  let T (r : Radius) := o.duration / r.val^q
  have hc : Continuous c := (dilation_continuous q).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (o.embedding.continuous.comp continuous_fst))
  have hInv : Continuous (invariant q) := by
    unfold invariant
    fun_prop
  let n : ℕ := 2 * q + 2
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  let recover (p : Phase) : ℝ := (-2 * invariant q p) ^ ((n : ℝ)⁻¹)
  have hrecoverCont : Continuous recover :=
    (Real.continuous_rpow_const (inv_nonneg.mpr hn.le)).comp (continuous_const.mul hInv)
  have hrecover (θr : PhaseCircle × Radius) : recover (c θr) = θr.2.val := by
    have hr : 0 < θr.2.val := θr.2.property
    change (-2 * invariant q (dilation q θr.2.val (o.phase θr.1))) ^ ((n : ℝ)⁻¹) = _
    rw [invariant_dilation q hr, o.invariant_eq]
    have he : -2 * (θr.2.val ^ (2*q+2) * -(1/2 : ℝ)) = θr.2.val ^ n := by
      dsimp [n]
      ring
    rw [he, ← Real.rpow_natCast_mul hr.le, mul_inv_cancel₀ hn.ne', Real.rpow_one]
  let rad (p : Set.range c) : Radius := ⟨recover p.val, by
    obtain ⟨θr, h⟩ := p.property
    change 0 < recover p.val
    rw [← h, hrecover]
    exact θr.2.property⟩
  have hradCont : Continuous rad := (hrecoverCont.comp continuous_subtype_val).subtype_mk _
  let cn (θr : PhaseCircle × Radius) : Set.range c := ⟨c θr, Set.mem_range_self θr⟩
  have hcr (θr : PhaseCircle × Radius) : rad (cn θr) = θr.2 := Subtype.ext (hrecover θr)
  let normalized (p : Set.range c) : Set.range o.phase :=
    ⟨dilation q (rad p).val⁻¹ p.val, by
      rcases p with ⟨z, ⟨θr, hz⟩⟩
      subst z
      change dilation q (rad (cn θr)).val⁻¹ (dilation q θr.2.val (o.phase θr.1)) ∈ Set.range o.phase
      rw [hcr θr, dilation_cancel q (ne_of_gt θr.2.property)]
      exact Set.mem_range_self θr.1⟩
  have hrval : Continuous (fun p : Set.range c => (rad p).val) := continuous_subtype_val.comp hradCont
  have hnr : Continuous normalized :=
    ((dilation_continuous q).comp
      ((hrval.inv₀ (fun p => ne_of_gt (rad p).property)).prodMk continuous_subtype_val)).subtype_mk _
  let inverse (p : Set.range c) := (o.embedding.toHomeomorph.symm (normalized p), rad p)
  have hinverseCont : Continuous inverse :=
    (o.embedding.toHomeomorph.symm.continuous.comp hnr).prodMk hradCont
  have hleft : Function.LeftInverse inverse cn := by
    intro θr
    have hnormalized : normalized (cn θr) = ⟨o.phase θr.1, Set.mem_range_self θr.1⟩ := by
      apply Subtype.ext
      change dilation q (rad (cn θr)).val⁻¹ (dilation q θr.2.val (o.phase θr.1)) = _
      rw [hcr θr, dilation_cancel q (ne_of_gt θr.2.property)]
    exact Prod.ext (by
      change o.embedding.toHomeomorph.symm (normalized (cn θr)) = θr.1
      rw [hnormalized, o.embedding.toHomeomorph_symm_apply]) (hcr θr)
  have hcn : Topology.IsEmbedding cn := hleft.isEmbedding hinverseCont (hc.subtype_mk _)
  refine ⟨c, T, Topology.IsEmbedding.subtypeVal.comp hcn, ?_⟩
  intro r
  have hr : 0 < r.val := r.property
  have hT : 0 < T r := div_pos o.duration_pos (pow_pos hr _)
  refine ⟨hT, ?_⟩
  have hleaf : leaf c T r =
      fun t => dilation q r.val (o.phase (↑((r.val^q * t) / o.duration : ℝ) : PhaseCircle)) := by
    funext t
    have he : t / (o.duration / r.val^q) = r.val^q * t / o.duration := by
      rw [div_div_eq_mul_div, mul_comm t]
    simpa only [leaf, c, T, he]
  rw [hleaf]
  exact dilatedTrajectory q o.trajectory hr

end OMA.ChazyShooting


theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00087.main := by
  intro q hq
  exact OMA.ChazyShooting.cylinder_from_base q (Classical.choice (OMA.ChazyShooting.exists_baseOrbit q hq))

import OMAStatements.S_mo_330432

open OMA.S_mo_330432
open Filter MeasureTheory
open scoped Topology

namespace OMA.P_mo_330432

private lemma exp_decay_of_hasDerivAt {V : ℝ → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hV_nonneg : ∀ t ≥ 0, 0 ≤ V t)
    (hV_deriv : ∀ t ≥ 0, ∃ d, HasDerivAt V d t ∧ d ≤ -lam * V t) :
    Tendsto V atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t => Real.exp (lam * t) * V t
  have hg_deriv : ∀ t ≥ 0, ∃ dg, HasDerivAt g dg t ∧ dg ≤ 0 := by
    intro t ht
    rcases hV_deriv t ht with ⟨d, hd, hle⟩
    have hexp : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
    refine ⟨Real.exp (lam * t) * lam * V t + Real.exp (lam * t) * d, hexp.mul hd, ?_⟩
    have h1 : Real.exp (lam * t) * lam * V t + Real.exp (lam * t) * d =
        Real.exp (lam * t) * (lam * V t + d) := by ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t ht
      rcases hg_deriv t ht with ⟨dg, hdg, _⟩
      exact hdg.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rcases hg_deriv t ht.le with ⟨dg, hdg, _⟩
      exact hdg.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rcases hg_deriv t ht.le with ⟨dg, hdg, hle⟩
      rwa [hdg.deriv]
  have hbound : ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-lam * t) := by
    intro t ht
    have hle : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
    have hpos : 0 < Real.exp (lam * t) := Real.exp_pos _
    calc V t = Real.exp (lam * t) * V t * Real.exp (-lam * t) := by
          rw [mul_right_comm, ← Real.exp_add]
          simp
      _ ≤ V 0 * Real.exp (-lam * t) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have htop : Tendsto (fun t => V 0 * Real.exp (-lam * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => -lam * t) atTop atBot := by
      have := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
      simpa using this
    have h2 : Tendsto (fun t => Real.exp (-lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (V 0)
  exact squeeze_zero' (eventually_atTop.mpr ⟨0, hV_nonneg⟩)
    (eventually_atTop.mpr ⟨0, hbound⟩) htop

private lemma tendsto_of_lyapunov {V x : ℝ → ℝ} {xs : ℝ}
    (hx_pos : ∀ t ≥ 0, 0 < x t)
    (hV_zero : Tendsto (fun t => V (x t)) atTop (𝓝 0))
    (hV_coerc : ∀ ε > 0, ∃ δ > 0, ∀ r > 0, V r < δ → |r - xs| < ε) :
    Tendsto x atTop (𝓝 xs) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hV_coerc ε hε with ⟨δ, hδ, hcoerc⟩
  rw [Metric.tendsto_atTop] at hV_zero
  rcases hV_zero δ hδ with ⟨N, hN⟩
  refine ⟨max N 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right N 0) ht
  have htN : N ≤ t := le_trans (le_max_left N 0) ht
  have hVt : |V (x t)| < δ := by
    simpa [Real.dist_eq] using hN t htN
  have hVt' : V (x t) < δ := (abs_lt.mp hVt).2
  simpa [Real.dist_eq] using hcoerc (x t) (hx_pos t ht0) hVt'

private noncomputable def V1 (xs r : ℝ) : ℝ := r - xs - xs * Real.log (r / xs)

private lemma V1_nonneg {xs r : ℝ} (hxs : 0 < xs) (hr : 0 < r) : 0 ≤ V1 xs r := by
  unfold V1
  have h := Real.log_le_sub_one_of_pos (div_pos hr hxs)
  have hmul := mul_le_mul_of_nonneg_left h hxs.le
  have hcalc : xs * (r / xs - 1) = r - xs := by
    field_simp [hxs.ne']
  linarith

private lemma V1_pos_of_ne {xs r : ℝ} (hxs : 0 < xs) (hr : 0 < r) (hne : r ≠ xs) :
    0 < V1 xs r := by
  unfold V1
  have hne' : r / xs ≠ 1 := by
    intro h
    apply hne
    rwa [div_eq_one_iff_eq hxs.ne'] at h
  have h := Real.log_lt_sub_one_of_pos (div_pos hr hxs) hne'
  have hmul := mul_lt_mul_of_pos_left h hxs
  have hcalc : xs * (r / xs - 1) = r - xs := by
    field_simp [hxs.ne']
  linarith

private lemma V1_le_sq_div {xs r : ℝ} (hxs : 0 < xs) (hr : 0 < r) :
    V1 xs r ≤ (r - xs) ^ 2 / r := by
  unfold V1
  have h := Real.log_le_sub_one_of_pos (div_pos hxs hr)
  have hlog : Real.log (xs / r) = -Real.log (r / xs) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog] at h
  have hmul := mul_le_mul_of_nonneg_left h hxs.le
  have hcalc : xs * (xs / r - 1) + (r - xs) = (r - xs) ^ 2 / r := by
    field_simp [hr.ne']
    ring
  linarith

private lemma V1_hasDerivAt {xs r : ℝ} (hxs : 0 < xs) (hr : 0 < r) :
    HasDerivAt (V1 xs) ((r - xs) / r) r := by
  unfold V1
  have h1 : HasDerivAt (fun s => s - xs) 1 r := (hasDerivAt_id r).sub_const xs
  have hdiv : HasDerivAt (fun s => s / xs) (1 / xs) r := (hasDerivAt_id r).div_const xs
  have hlog : HasDerivAt (fun s => Real.log (s / xs)) ((1 / xs) / (r / xs)) r :=
    hdiv.log (div_pos hr hxs).ne'
  have h2 : HasDerivAt (fun s => xs * Real.log (s / xs)) (xs * ((1 / xs) / (r / xs))) r :=
    hlog.const_mul xs
  have h3 := h1.sub h2
  have heq : (r - xs) / r = 1 - xs * ((1 / xs) / (r / xs)) := by
    field_simp [hxs.ne', hr.ne']
  rw [heq]
  exact h3

private lemma V1_coerc {xs : ℝ} (hxs : 0 < xs) :
    ∀ ε > 0, ∃ δ > 0, ∀ r > 0, V1 xs r < δ → |r - xs| < ε := by
  intro ε hε
  let e := min ε (xs / 2)
  have he_pos : 0 < e := lt_min hε (half_pos hxs)
  have he_le : e ≤ ε := min_le_left _ _
  have he_lt : e < xs := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hxs)
  have hleft_pos : 0 < xs - e := by linarith
  have hright_pos : 0 < xs + e := by linarith
  have hV_left : 0 < V1 xs (xs - e) := V1_pos_of_ne hxs hleft_pos (by linarith)
  have hV_right : 0 < V1 xs (xs + e) := V1_pos_of_ne hxs hright_pos (by linarith)
  have hanti : AntitoneOn (V1 xs) (Set.Ioc 0 xs) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 xs)
    · intro r hr
      exact (V1_hasDerivAt hxs hr.1).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      exact (V1_hasDerivAt hxs hr.1).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      rw [(V1_hasDerivAt hxs hr.1).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) hr.1.le
  have hmono : MonotoneOn (V1 xs) (Set.Ici xs) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici xs)
    · intro r hr
      exact (V1_hasDerivAt hxs (lt_of_lt_of_le hxs hr)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact (V1_hasDerivAt hxs (lt_trans hxs hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(V1_hasDerivAt hxs (lt_trans hxs hr)).deriv]
      exact div_nonneg (by linarith [Set.mem_Ioi.mp hr]) (lt_trans hxs hr).le
  refine ⟨min (V1 xs (xs - e)) (V1 xs (xs + e)), lt_min hV_left hV_right, ?_⟩
  intro r hr hlt
  have h1 : V1 xs r < V1 xs (xs - e) := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : V1 xs r < V1 xs (xs + e) := lt_of_lt_of_le hlt (min_le_right _ _)
  rw [abs_lt]
  constructor
  · by_contra hle
    push_neg at hle
    have hre : r ≤ xs - e := by linarith
    have := hanti ⟨hr, by linarith⟩ ⟨hleft_pos, by linarith⟩ hre
    linarith
  · by_contra hle
    push_neg at hle
    have hre : xs + e ≤ r := by linarith
    have := hmono (by linarith : xs ≤ xs + e) (by linarith : xs ≤ r) hre
    linarith

private noncomputable def V2 (b : ℝ) (f : ℝ → ℝ) (xs r : ℝ) : ℝ :=
  (1 / b) * ∫ s in xs..r, (f s - f xs)

private lemma V2_integrable {f : ℝ → ℝ} {xs r : ℝ}
    (hxs : 0 < xs) (hr : 0 < r) (hcont : ContinuousOn f (Set.Ioi 0)) :
    IntervalIntegrable (fun s => f s - f xs) volume xs r := by
  apply ContinuousOn.intervalIntegrable
  refine (hcont.sub continuousOn_const).mono ?_
  intro s hs
  rw [Set.uIcc] at hs
  exact lt_of_lt_of_le (lt_min hxs hr) hs.1

private lemma V2_nonneg {b : ℝ} {f : ℝ → ℝ} {xs r : ℝ}
    (hb : 0 < b) (hxs : 0 < xs) (hr : 0 < r)
    (hmono : StrictMonoOn f (Set.Ioi 0)) :
    0 ≤ V2 b f xs r := by
  unfold V2
  apply mul_nonneg (by positivity)
  rcases le_total xs r with hle | hle
  · apply intervalIntegral.integral_nonneg hle
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hxs hs.1
    linarith [hmono.monotoneOn hxs hs_pos hs.1]
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hle
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hr hs.1
    simp only [neg_sub]
    linarith [hmono.monotoneOn hs_pos hxs hs.2]

private lemma V2_le_prod {b : ℝ} {f : ℝ → ℝ} {xs r : ℝ}
    (hb : 0 < b) (hxs : 0 < xs) (hr : 0 < r)
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : StrictMonoOn f (Set.Ioi 0)) :
    V2 b f xs r ≤ (1 / b) * ((f r - f xs) * (r - xs)) := by
  unfold V2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total xs r with hle | hle
  · have hint1 := V2_integrable hxs hr hcont
    have hint2 : IntervalIntegrable (fun _ => f r - f xs) volume xs r :=
      intervalIntegrable_const
    have hle_int : ∫ s in xs..r, (f s - f xs) ≤ ∫ _ in xs..r, (f r - f xs) := by
      apply intervalIntegral.integral_mono_on hle hint1 hint2
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hxs hs.1
      linarith [hmono.monotoneOn hs_pos hr hs.2]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle_int
    exact hle_int
  · rw [intervalIntegral.integral_symm]
    have hint1 : IntervalIntegrable (fun s => f s - f xs) volume r xs :=
      (V2_integrable hxs hr hcont).symm
    have hint2 : IntervalIntegrable (fun _ => f r - f xs) volume r xs :=
      intervalIntegrable_const
    have hge_int : ∫ _ in r..xs, (f r - f xs) ≤ ∫ s in r..xs, (f s - f xs) := by
      apply intervalIntegral.integral_mono_on hle hint2 hint1
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hr hs.1
      linarith [hmono.monotoneOn hr hs_pos hs.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge_int
    linarith

private lemma V2_hasDerivAt {b : ℝ} {f : ℝ → ℝ} {xs r : ℝ}
    (hxs : 0 < xs) (hr : 0 < r) (hcont : ContinuousOn f (Set.Ioi 0)) :
    HasDerivAt (V2 b f xs) ((1 / b) * (f r - f xs)) r := by
  unfold V2
  have hsub : ContinuousOn (fun s => f s - f xs) (Set.Ioi 0) :=
    hcont.sub continuousOn_const
  have hint := V2_integrable hxs hr hcont
  have hmeas : StronglyMeasurableAtFilter (fun s => f s - f xs) (𝓝 r) :=
    hsub.stronglyMeasurableAtFilter isOpen_Ioi r hr
  have hca : ContinuousAt (fun s => f s - f xs) r :=
    hsub.continuousAt (Ioi_mem_nhds hr)
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_mul (1 / b)

private lemma V2_pos_of_ne {b : ℝ} {f : ℝ → ℝ} {xs r : ℝ}
    (hb : 0 < b) (hxs : 0 < xs) (hr : 0 < r) (hne : r ≠ xs)
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : StrictMonoOn f (Set.Ioi 0)) :
    0 < V2 b f xs r := by
  unfold V2
  apply mul_pos (by positivity)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set m := (r + xs) / 2 with hm
    have hm1 : r < m := by linarith [hm]
    have hm2 : m < xs := by linarith [hm]
    have hm_pos : 0 < m := by linarith [hm]
    have hint_mr : IntervalIntegrable (fun s => f s - f xs) volume m r := by
      apply ContinuousOn.intervalIntegrable
      refine (hcont.sub continuousOn_const).mono ?_
      intro s hs
      rw [Set.uIcc] at hs
      exact lt_of_lt_of_le (lt_min hm_pos hr) hs.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (V2_integrable hxs hm_pos hcont) hint_mr
    have h1 : 0 ≤ ∫ s in xs..m, (f s - f xs) := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg hm2.le
      intro s hs
      simp only [neg_sub]
      linarith [hmono.monotoneOn (lt_of_lt_of_le hm_pos hs.1) hxs hs.2]
    have h2 : (xs - r) / 2 * (f xs - f m) ≤ ∫ s in m..r, (f s - f xs) := by
      rw [intervalIntegral.integral_symm]
      have hint_rm : IntervalIntegrable (fun s => f s - f xs) volume r m := hint_mr.symm
      have hle : ∫ s in r..m, (f s - f xs) ≤ ∫ _ in r..m, (f m - f xs) := by
        apply intervalIntegral.integral_mono_on hm1.le hint_rm intervalIntegrable_const
        intro s hs
        linarith [hmono.monotoneOn (lt_of_lt_of_le hr hs.1) hm_pos hs.2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have : m - r = (xs - r) / 2 := by linarith [hm]
      rw [this] at hle
      linarith
    have hpos : 0 < (xs - r) / 2 * (f xs - f m) :=
      mul_pos (by linarith) (sub_pos.mpr (hmono hm_pos hxs hm2))
    linarith
  · set m := (xs + r) / 2 with hm
    have hm1 : xs < m := by linarith [hm]
    have hm2 : m < r := by linarith [hm]
    have hm_pos : 0 < m := by linarith [hm]
    have hint_mr : IntervalIntegrable (fun s => f s - f xs) volume m r := by
      apply ContinuousOn.intervalIntegrable
      refine (hcont.sub continuousOn_const).mono ?_
      intro s hs
      rw [Set.uIcc] at hs
      exact lt_of_lt_of_le (lt_min hm_pos hr) hs.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (V2_integrable hxs hm_pos hcont) hint_mr
    have h1 : 0 ≤ ∫ s in xs..m, (f s - f xs) := by
      apply intervalIntegral.integral_nonneg hm1.le
      intro s hs
      linarith [hmono.monotoneOn hxs (lt_of_lt_of_le hxs hs.1) hs.1]
    have h2 : (r - xs) / 2 * (f m - f xs) ≤ ∫ s in m..r, (f s - f xs) := by
      have hle : ∫ _ in m..r, (f m - f xs) ≤ ∫ s in m..r, (f s - f xs) := by
        apply intervalIntegral.integral_mono_on hm2.le intervalIntegrable_const hint_mr
        intro s hs
        linarith [hmono.monotoneOn hm_pos (lt_of_lt_of_le hm_pos hs.1) hs.1]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have : r - m = (r - xs) / 2 := by linarith [hm]
      rw [this] at hle
      exact hle
    have hpos : 0 < (r - xs) / 2 * (f m - f xs) :=
      mul_pos (by linarith) (sub_pos.mpr (hmono hxs hm_pos hm1))
    linarith

private lemma V2_coerc {b : ℝ} {f : ℝ → ℝ} {xs : ℝ}
    (hb : 0 < b) (hxs : 0 < xs)
    (hcont : ContinuousOn f (Set.Ioi 0)) (hmono : StrictMonoOn f (Set.Ioi 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ r > 0, V2 b f xs r < δ → |r - xs| < ε := by
  intro ε hε
  let e := min ε (xs / 2)
  have he_pos : 0 < e := lt_min hε (half_pos hxs)
  have he_le : e ≤ ε := min_le_left _ _
  have he_lt : e < xs := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hxs)
  have hleft_pos : 0 < xs - e := by linarith
  have hright_pos : 0 < xs + e := by linarith
  have hV_left : 0 < V2 b f xs (xs - e) := V2_pos_of_ne hb hxs hleft_pos (by linarith) hcont hmono
  have hV_right : 0 < V2 b f xs (xs + e) := V2_pos_of_ne hb hxs hright_pos (by linarith) hcont hmono
  have hanti : AntitoneOn (V2 b f xs) (Set.Ioc 0 xs) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 xs)
    · intro r hr
      exact (V2_hasDerivAt hxs hr.1 hcont).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      exact (V2_hasDerivAt hxs hr.1 hcont).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      rw [(V2_hasDerivAt hxs hr.1 hcont).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (hmono.monotoneOn hr.1 hxs hr.2.le))
  have hmono_V : MonotoneOn (V2 b f xs) (Set.Ici xs) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici xs)
    · intro r hr
      exact (V2_hasDerivAt hxs (lt_of_lt_of_le hxs hr) hcont).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact (V2_hasDerivAt hxs (lt_trans hxs hr) hcont).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(V2_hasDerivAt hxs (lt_trans hxs hr) hcont).deriv]
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (hmono.monotoneOn hxs (lt_trans hxs hr) hr.le))
  refine ⟨min (V2 b f xs (xs - e)) (V2 b f xs (xs + e)), lt_min hV_left hV_right, ?_⟩
  intro r hr hlt
  have h1 : V2 b f xs r < V2 b f xs (xs - e) := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : V2 b f xs r < V2 b f xs (xs + e) := lt_of_lt_of_le hlt (min_le_right _ _)
  rw [abs_lt]
  constructor
  · by_contra hle
    push_neg at hle
    have hre : r ≤ xs - e := by linarith
    have := hanti ⟨hr, by linarith⟩ ⟨hleft_pos, by linarith⟩ hre
    linarith
  · by_contra hle
    push_neg at hle
    have hre : xs + e ≤ r := by linarith
    have := hmono_V (by linarith : xs ≤ xs + e) (by linarith : xs ≤ r) hre
    linarith

private lemma part1 :
    ∀ (a b c : ℝ) (f : ℝ → ℝ) (x1s x2s : ℝ),
      0 < a → 0 < b → 0 < c → 0 < x1s → 0 < x2s →
      ContinuousOn f (Set.Ioi 0) → StrictMonoOn f (Set.Ioi 0) → (∀ r > 0, 0 < f r) →
      a - f x2s * x1s = 0 → b * x1s - c * x2s = 0 →
      (∀ y1 y2 : ℝ, 0 < y1 → 0 < y2 → a - f y2 * y1 = 0 → b * y1 - c * y2 = 0 →
        y1 = x1s ∧ y2 = x2s) ∧
      (∀ x1 x2 : ℝ → ℝ,
        (∀ t ≥ 0, 0 < x1 t ∧ 0 < x2 t ∧
          HasDerivAt x1 (a - f (x2 t) * x1 t) t ∧
          HasDerivAt x2 (b * x1 t - c * x2 t) t) →
        Tendsto x1 atTop (𝓝 x1s) ∧ Tendsto x2 atTop (𝓝 x2s)) ∧
      (∀ u : ℝ → ℝ,
        (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (a - f (b / c * u t) * u t) t) →
        Tendsto u atTop (𝓝 x1s)) := by
  intro a b c f x1s x2s ha hb hc hx1s hx2s hcont hmono hfpos heq1 heq2
  have ha_eq : a = f x2s * x1s := by linarith
  have hbc_eq : b * x1s = c * x2s := by linarith
  have hx2s_eq : x2s = b / c * x1s := by
    field_simp [hc.ne']
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro y1 y2 hy1 hy2 hyeq1 hyeq2
    have hy2_eq : y2 = b / c * y1 := by
      field_simp [hc.ne']
      linarith
    have hy1_eq : y1 = x1s := by
      rcases lt_trichotomy y1 x1s with hlt | rfl | hgt
      · have hy2_lt : y2 < x2s := by
          rw [hy2_eq, hx2s_eq]
          exact mul_lt_mul_of_pos_left hlt (div_pos hb hc)
        have hflt : f y2 < f x2s := hmono hy2 hx2s hy2_lt
        have hprod : f y2 * y1 < f x2s * x1s :=
          mul_lt_mul'' hflt hlt (hfpos y2 hy2).le hy1.le
        linarith
      · rfl
      · have hy2_gt : x2s < y2 := by
          rw [hy2_eq, hx2s_eq]
          exact mul_lt_mul_of_pos_left hgt (div_pos hb hc)
        have hfgt : f x2s < f y2 := hmono hx2s hy2 hy2_gt
        have hprod : f x2s * x1s < f y2 * y1 :=
          mul_lt_mul'' hfgt hgt (hfpos x2s hx2s).le hx1s.le
        linarith
    refine ⟨hy1_eq, ?_⟩
    rw [hy2_eq, hx2s_eq, hy1_eq]
  · intro x1 x2 hode
    let V : ℝ → ℝ := fun t => V1 x1s (x1 t) + V2 b f x2s (x2 t)
    let lam : ℝ := min (f x2s) c
    have hlam : 0 < lam := lt_min (hfpos x2s hx2s) hc
    have hV_zero : Tendsto V atTop (𝓝 0) := by
      apply exp_decay_of_hasDerivAt hlam
      · intro t ht
        rcases hode t ht with ⟨hx1, hx2, _, _⟩
        exact add_nonneg (V1_nonneg hx1s hx1) (V2_nonneg hb hx2s hx2 hmono)
      · intro t ht
        rcases hode t ht with ⟨hx1, hx2, hdx1, hdx2⟩
        have hd1 : HasDerivAt (fun s => V1 x1s (x1 s))
            (((x1 t - x1s) / x1 t) * (a - f (x2 t) * x1 t)) t :=
          (V1_hasDerivAt hx1s hx1).comp t hdx1
        have hd2 : HasDerivAt (fun s => V2 b f x2s (x2 s))
            (((1 / b) * (f (x2 t) - f x2s)) * (b * x1 t - c * x2 t)) t :=
          (V2_hasDerivAt hx2s hx2 hcont).comp t hdx2
        refine ⟨_, hd1.add hd2, ?_⟩
        have hident :
            ((x1 t - x1s) / x1 t) * (a - f (x2 t) * x1 t) +
            ((1 / b) * (f (x2 t) - f x2s)) * (b * x1 t - c * x2 t) =
            -f x2s * ((x1 t - x1s) ^ 2 / x1 t) -
            c * ((1 / b) * ((f (x2 t) - f x2s) * (x2 t - x2s))) := by
          rw [ha_eq]
          have : b * x1 t - c * x2 t = b * (x1 t - x1s) - c * (x2 t - x2s) := by linarith
          rw [this]
          field_simp [hx1.ne', hb.ne']
          ring
        rw [hident]
        have h1 : V1 x1s (x1 t) ≤ (x1 t - x1s) ^ 2 / x1 t := V1_le_sq_div hx1s hx1
        have h2 : V2 b f x2s (x2 t) ≤ (1 / b) * ((f (x2 t) - f x2s) * (x2 t - x2s)) :=
          V2_le_prod hb hx2s hx2 hcont hmono
        have h3 : lam * V1 x1s (x1 t) ≤ f x2s * V1 x1s (x1 t) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (V1_nonneg hx1s hx1)
        have h4 : lam * V2 b f x2s (x2 t) ≤ c * V2 b f x2s (x2 t) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (V2_nonneg hb hx2s hx2 hmono)
        have h5 : f x2s * V1 x1s (x1 t) ≤ f x2s * ((x1 t - x1s) ^ 2 / x1 t) :=
          mul_le_mul_of_nonneg_left h1 (hfpos x2s hx2s).le
        have h6 : c * V2 b f x2s (x2 t) ≤ c * ((1 / b) * ((f (x2 t) - f x2s) * (x2 t - x2s))) :=
          mul_le_mul_of_nonneg_left h2 hc.le
        simp only [V]
        linarith
    have hV1_zero : Tendsto (fun t => V1 x1s (x1 t)) atTop (𝓝 0) :=
      squeeze_zero'
        (eventually_atTop.mpr ⟨0, fun t ht => V1_nonneg hx1s (hode t ht).1⟩)
        (eventually_atTop.mpr ⟨0, fun t ht => by
          have := V2_nonneg hb hx2s (hode t ht).2.1 hmono
          simp only [V]
          linarith⟩)
        hV_zero
    have hV2_zero : Tendsto (fun t => V2 b f x2s (x2 t)) atTop (𝓝 0) :=
      squeeze_zero'
        (eventually_atTop.mpr ⟨0, fun t ht => V2_nonneg hb hx2s (hode t ht).2.1 hmono⟩)
        (eventually_atTop.mpr ⟨0, fun t ht => by
          have := V1_nonneg hx1s (hode t ht).1
          simp only [V]
          linarith⟩)
        hV_zero
    exact ⟨tendsto_of_lyapunov (fun t ht => (hode t ht).1) hV1_zero (V1_coerc hx1s),
           tendsto_of_lyapunov (fun t ht => (hode t ht).2.1) hV2_zero (V2_coerc hb hx2s hcont hmono)⟩
  · intro u hu
    have hV1_zero : Tendsto (fun t => V1 x1s (u t)) atTop (𝓝 0) := by
      apply exp_decay_of_hasDerivAt (hfpos x2s hx2s)
      · intro t ht
        exact V1_nonneg hx1s (hu t ht).1
      · intro t ht
        rcases hu t ht with ⟨hut, hdu⟩
        have hd : HasDerivAt (fun s => V1 x1s (u s))
            (((u t - x1s) / u t) * (a - f (b / c * u t) * u t)) t :=
          (V1_hasDerivAt hx1s hut).comp t hdu
        refine ⟨_, hd, ?_⟩
        have hident :
            ((u t - x1s) / u t) * (a - f (b / c * u t) * u t) =
            -f x2s * ((u t - x1s) ^ 2 / u t) -
            (u t - x1s) * (f (b / c * u t) - f x2s) := by
          rw [ha_eq]
          field_simp [hut.ne']
          ring
        rw [hident]
        have hcross : 0 ≤ (u t - x1s) * (f (b / c * u t) - f x2s) := by
          have hbc : 0 < b / c := div_pos hb hc
          have harg : 0 < b / c * u t := mul_pos hbc hut
          rcases le_total x1s (u t) with hle | hle
          · have hfle : f x2s ≤ f (b / c * u t) := by
              rw [hx2s_eq]
              exact hmono.monotoneOn (mul_pos hbc hx1s) harg (mul_le_mul_of_nonneg_left hle hbc.le)
            exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hfle)
          · have hfle : f (b / c * u t) ≤ f x2s := by
              rw [hx2s_eq]
              exact hmono.monotoneOn harg (mul_pos hbc hx1s) (mul_le_mul_of_nonneg_left hle hbc.le)
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hfle)
        have h1 : V1 x1s (u t) ≤ (u t - x1s) ^ 2 / u t := V1_le_sq_div hx1s hut
        have h2 : f x2s * V1 x1s (u t) ≤ f x2s * ((u t - x1s) ^ 2 / u t) :=
          mul_le_mul_of_nonneg_left h1 (hfpos x2s hx2s).le
        linarith
    exact tendsto_of_lyapunov (fun t ht => (hu t ht).1) hV1_zero (V1_coerc hx1s)

private lemma part2 :
    ∃ (a : ℝ) (f g : ℝ → ℝ) (P Q : ℝ → ℝ → ℝ → ℝ) (x y z u : ℝ → ℝ) (L : ℝ),
      0 < a ∧
      ContinuousOn f (Set.Ioi 0) ∧ StrictMonoOn f (Set.Ioi 0) ∧
      (∀ r > 0, 0 < f r ∧ 0 < g r ∧ 0 < deriv g r) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)
        {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ => Q p.1 p.2.1 p.2.2)
        {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} ∧
      (∀ r > 0, (a - g r * r = 0 ↔
        ∃ y0 > 0, ∃ z0 > 0, a - f y0 * r = 0 ∧ P r y0 z0 = 0 ∧ Q r y0 z0 = 0)) ∧
      x 0 = u 0 ∧
      (∀ t ≥ 0, 0 < x t ∧ 0 < y t ∧ 0 < z t ∧ 0 < u t ∧
        HasDerivAt x (a - f (y t) * x t) t ∧
        HasDerivAt y (P (x t) (y t) (z t)) t ∧
        HasDerivAt z (Q (x t) (y t) (z t)) t ∧
        HasDerivAt u (a - g (u t) * u t) t) ∧
      Tendsto u atTop (𝓝 L) ∧ ¬ Tendsto x atTop (𝓝 L) := by
  let P : ℝ → ℝ → ℝ → ℝ := fun X _ Z => ((X - 1) * X - (3 - Z) * (Z - 2)) / X ^ 2
  let Q : ℝ → ℝ → ℝ → ℝ := fun X _ _ => 1 - X
  let x : ℝ → ℝ := fun t => 1 + Real.sin t / 2
  let y : ℝ → ℝ := fun t => (1 - Real.cos t / 2) / (1 + Real.sin t / 2)
  let z : ℝ → ℝ := fun t => 2 + Real.cos t / 2
  let u : ℝ → ℝ := fun _ => 1
  refine ⟨1, id, id, P, Q, x, y, z, u, 1,
    zero_lt_one, continuousOn_id, strictMonoOn_id, ?_, ?_, ?_, ?_, ?_, ?_,
    tendsto_const_nhds, ?_⟩
  · intro r hr
    exact ⟨hr, hr, by simp⟩
  · have hnum : Continuous (fun p : ℝ × ℝ × ℝ => (p.1 - 1) * p.1 - (3 - p.2.2) * (p.2.2 - 2)) := by
      fun_prop
    have hden : Continuous (fun p : ℝ × ℝ × ℝ => p.1 ^ 2) := by fun_prop
    exact hnum.continuousOn.div hden.continuousOn (fun p hp => pow_ne_zero 2 hp.1.ne')
  · exact (continuous_const.sub continuous_fst).continuousOn
  · intro r hr
    constructor
    · intro h
      simp only [id] at h
      have hr1 : r = 1 := by nlinarith
      subst hr1
      refine ⟨1, zero_lt_one, 2, two_pos, ?_, ?_, ?_⟩
      · norm_num
      · simp [P]
      · simp [Q]
    · rintro ⟨y0, _, z0, _, _, _, hQ⟩
      simp only [Q] at hQ
      have hr1 : r = 1 := by linarith
      subst hr1
      norm_num
  · simp [x, u]
  · intro t _
    have hsin_lb : -1 ≤ Real.sin t := Real.neg_one_le_sin t
    have hcos_ub : Real.cos t ≤ 1 := Real.cos_le_one t
    have hcos_lb : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    have hx_pos : 0 < x t := by simp only [x]; linarith
    have hnum_pos : 0 < 1 - Real.cos t / 2 := by linarith
    have hy_pos : 0 < y t := div_pos hnum_pos hx_pos
    have hz_pos : 0 < z t := by simp only [z]; linarith
    have hdx : HasDerivAt x (Real.cos t / 2) t :=
      ((Real.hasDerivAt_sin t).div_const 2).const_add 1
    have hdn : HasDerivAt (fun s => 1 - Real.cos s / 2) (Real.sin t / 2) t := by
      simpa [neg_div, neg_neg] using ((Real.hasDerivAt_cos t).div_const 2).const_sub 1
    have hdy : HasDerivAt y
        (((Real.sin t / 2) * (1 + Real.sin t / 2) - (1 - Real.cos t / 2) * (Real.cos t / 2)) /
          (1 + Real.sin t / 2) ^ 2) t :=
      hdn.div hdx hx_pos.ne'
    have hdz : HasDerivAt z (-Real.sin t / 2) t :=
      ((Real.hasDerivAt_cos t).div_const 2).const_add 2
    refine ⟨hx_pos, hy_pos, hz_pos, zero_lt_one, ?_, ?_, ?_, ?_⟩
    · convert hdx using 1
      have hx_ne : 1 + Real.sin t / 2 ≠ 0 := hx_pos.ne'
      simp only [id, x, y]
      rw [div_mul_cancel₀ _ hx_ne]
      ring
    · convert hdy using 1
      simp only [P, x, z]
      ring
    · convert hdz using 1
      simp only [Q, x]
      ring
    · simpa [u] using hasDerivAt_const t (1 : ℝ)
  · intro htend
    rw [Metric.tendsto_atTop] at htend
    rcases htend (1 / 4) (by norm_num) with ⟨N, hN⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max N 0 / (2 * Real.pi))
    set t := Real.pi / 2 + (n : ℝ) * (2 * Real.pi) with ht_def
    have htN : N ≤ t := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hmul : max N 0 < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hn
      have hpi : 0 < Real.pi / 2 := by positivity
      have hleN : N ≤ max N 0 := le_max_left N 0
      linarith [ht_def]
    have hdist := hN t htN
    have hsin : Real.sin t = 1 := by
      simp only [t]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    simp only [Real.dist_eq, x, hsin] at hdist
    norm_num at hdist

end OMA.P_mo_330432

theorem OMA.solution : type_of% @OMA.S_mo_330432.main :=
  ⟨OMA.P_mo_330432.part1, OMA.P_mo_330432.part2⟩

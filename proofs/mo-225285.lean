import OMAStatements.S_mo_225285

namespace OMA.P_mo_225285

open OMA.S_mo_225285
open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology NNReal ENNReal

noncomputable section

private abbrev D := Ioo (0 : ℝ) 100
private abbrev J := Icc (0 : ℝ) 100
private abbrev Middle := Icc (25 : ℝ) 75

private lemma closure_D : closure D = J := closure_Ioo (by norm_num)

private lemma in_middle (x : ℝ) (hx : x ∈ Middle) : x ∈ D :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma open_integral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma interval_from_D {f : ℝ → ℝ} (h : IntegrableOn f D) :
    IntervalIntegrable f volume 0 100 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num) (by finiteness)).mpr h

private lemma restrict_interval {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 100)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100) :
    IntervalIntegrable f volume a b := by
  apply h.mono_set
  rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 100)]
  exact Icc_subset_Icc ha hb

private lemma ac_on {u : ℝ → ℝ} (h : H1Interval D u) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100) :
    AbsolutelyContinuousOnInterval u a b :=
  h.2.2.2 a b hab (closure_D.symm ▸ ⟨ha, hab.trans hb⟩)
    (closure_D.symm ▸ ⟨ha.trans hab, hb⟩) (Ioo_subset_Ioo ha hb)

private lemma cont_on_J {u : ℝ → ℝ} (h : H1Interval D u) : ContinuousOn u J :=
  closure_D ▸ h.1

private lemma cont_integrable {f : ℝ → ℝ} (h : ContinuousOn f J) :
    IntervalIntegrable f volume 0 100 := h.intervalIntegrable_of_Icc (by norm_num)

private lemma integral_subinterval_le {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 100) (hn : ∀ x, 0 ≤ f x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100) :
    (∫ x in a..b, f x) ≤ ∫ x in 0..100, f x :=
  integral_mono_interval ha hab hb (ae_of_all _ hn) hf

private lemma lipschitz_H1 {f : ℝ → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) :
    H1Interval D f := by
  refine ⟨h.continuous.continuousOn, ?_, ?_, fun a b _ _ _ _ =>
    h.lipschitzOnWith.absolutelyContinuousOnInterval⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num) (by finiteness)).mp
      (cont_integrable (h.continuous.pow 2).continuousOn)
  · refine (integrableOn_const (C := (K : ℝ)^2) (by simp : volume D ≠ ∞)).mono'
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq).mpr (by simpa using (norm_deriv_le_of_lipschitz (x₀ := x) h))

private def phase (v : ℝ → ℝ) (x : ℝ) : ℝ := deriv v x ^ 2 + (1 - v x) ^ 2

private def density (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x ^ 2 * v x ^ 2 + deriv v x ^ 2 + (1 - v x) ^ 2

private lemma phase_le_density (u v : ℝ → ℝ) (x : ℝ) : phase v x ≤ density u v x := by
  unfold phase density
  linarith [mul_nonneg (sq_nonneg (deriv u x)) (sq_nonneg (v x))]

private lemma phase_nn (v : ℝ → ℝ) (x : ℝ) : 0 ≤ phase v x := by unfold phase; positivity

private lemma density_nn (u v : ℝ → ℝ) (x : ℝ) : 0 ≤ density u v x :=
  (phase_nn v x).trans (phase_le_density u v x)

private lemma phase_int {v : ℝ → ℝ} (hv : H1Interval D v) :
    IntervalIntegrable (phase v) volume 0 100 :=
  (interval_from_D hv.2.2.1).add
    (cont_integrable ((continuousOn_const.sub (cont_on_J hv)).pow 2))

private lemma density_int {u v : ℝ → ℝ} (hu : H1Interval D u) (hv : H1Interval D v) :
    IntervalIntegrable (density u v) volume 0 100 := by
  have hmul : IntervalIntegrable (fun x => deriv u x ^ 2 * v x ^ 2) volume 0 100 :=
    (interval_from_D hu.2.2.1).mul_continuousOn (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 100)]
      exact (cont_on_J hv).pow 2)
  exact (hmul.add (interval_from_D hv.2.2.1)).add
    (cont_integrable ((continuousOn_const.sub (cont_on_J hv)).pow 2))

private lemma energy_as_integral (u v : ℝ → ℝ) :
    EnergyOne D u v = ∫ x in 0..100, density u v x :=
  (open_integral (by norm_num) (density u v)).symm

private lemma range_on_D {v : ℝ → ℝ} (hv : H1Interval D v)
    (hae : ∀ᵐ x ∂(volume.restrict D), 0 ≤ v x ∧ v x ≤ 1) :
    ∀ x ∈ D, 0 ≤ v x ∧ v x ≤ 1 := by
  let w : ℝ → ℝ := fun x => min (max (v x) 0) 1
  have hvc := hv.1.mono (subset_closure : D ⊆ closure D)
  have hvc' : ContinuousOn w D := (hvc.sup' continuousOn_const).inf' continuousOn_const
  have heq : v =ᵐ[volume.restrict D] w :=
    hae.mono fun x hx => by simp [w, max_eq_left hx.1, min_eq_left hx.2]
  intro x hx
  have h := Measure.eqOn_open_of_ae_eq (μ := volume) heq isOpen_Ioo hvc hvc' hx
  rw [h]
  exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- The phase energy controls the change of the squared deficit. -/
private lemma phase_diff {v : ℝ → ℝ} (hv : H1Interval D v) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100) :
    |(1 - v b)^2 - (1 - v a)^2| ≤ ∫ x in a..b, phase v x := by
  let w : ℝ → ℝ := fun x => 1 - v x
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => (1 : ℝ)) (uIcc a b) := contDiff_const.contDiffOn
  have hw : AbsolutelyContinuousOnInterval w a b :=
    hc.absolutelyContinuousOnInterval.fun_sub (ac_on hv ha hab hb)
  have hsquare : (∫ x in a..b, deriv w x * w x + w x * deriv w x) =
      (1 - v b)^2 - (1 - v a)^2 := by
    simpa only [w, pow_two] using hw.integral_deriv_mul_eq_sub hw
  have hwi : IntervalIntegrable (fun x => deriv w x * w x + w x * deriv w x) volume a b :=
    (hw.intervalIntegrable_deriv.mul_continuousOn hw.continuousOn).add
      (hw.intervalIntegrable_deriv.continuousOn_mul hw.continuousOn)
  have hphase := restrict_interval (phase_int hv) ha hab hb
  rw [← hsquare, abs_le]
  constructor
  · have hneg := integral_mono_on hab hwi.neg hphase (fun x _ => by
      simp only [w, deriv_const_sub, phase, Pi.neg_apply]
      nlinarith [sq_nonneg (deriv v x - (1 - v x))])
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hneg
    linarith
  · apply integral_mono_on hab hwi hphase
    intro x _
    simp only [w, deriv_const_sub, phase]
    nlinarith [sq_nonneg (deriv v x + (1 - v x))]

private lemma phase_diff_in {v : ℝ → ℝ} (hv : H1Interval D v) {a b p q : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 100) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
    |(1 - v q)^2 - (1 - v p)^2| ≤ ∫ x in a..b, phase v x := by
  have hphase := restrict_interval (phase_int hv) ha (hp.1.trans hp.2) hb
  rcases le_total p q with hpq | hqp
  · exact (phase_diff hv (ha.trans hp.1) hpq (hq.2.trans hb)).trans
      (integral_mono_interval hp.1 hpq hq.2 (ae_of_all _ (phase_nn v)) hphase)
  · rw [abs_sub_comm]
    exact (phase_diff hv (ha.trans hq.1) hqp (hp.2.trans hb)).trans
      (integral_mono_interval hq.1 hqp hp.2 (ae_of_all _ (phase_nn v)) hphase)

private lemma high_point {u v : ℝ → ℝ} (hu : H1Interval D u) (hv : H1Interval D v)
    (henergy : EnergyOne D u v < 7/5) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 100) (hlen : 25 ≤ b - a) :
    ∃ x ∈ Ioo a b, 3/4 < v x := by
  by_contra! h
  have hab : a ≤ b := by linarith
  have hi := restrict_interval (density_int hu hv) ha hab hb
  have hmono := integral_mono_on_of_le_Ioo hab (intervalIntegrable_const (c := (1/16 : ℝ))) hi
    (fun x hx => show (1/16 : ℝ) ≤ density u v x by
      have hvx := h x hx
      have hs : (1/4 : ℝ)^2 ≤ (1 - v x)^2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hpos := sq_nonneg (deriv v x)
      apply le_trans _ (phase_le_density u v x)
      unfold phase
      linarith)
  have hsub := integral_subinterval_le (density_int hu hv) (density_nn u v) ha hab hb
  rw [energy_as_integral] at henergy
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

private lemma phase_large {u v : ℝ → ℝ} (hu : H1Interval D u) (hv : H1Interval D v)
    (henergy : EnergyOne D u v < 7/5) (hvD : ∀ x ∈ D, 0 ≤ v x ∧ v x ≤ 1)
    {a b p : ℝ} (ha : 0 ≤ a) (hb : b ≤ 100) (hlen : 25 ≤ b - a)
    (hp : p ∈ Ioo a b) (hsmall : v p < 1/10) : (7/10 : ℝ) < ∫ x in a..b, phase v x := by
  obtain ⟨q, hq, hqv⟩ := high_point hu hv henergy ha hb hlen
  have hq1 := (hvD q (Ioo_subset_Ioo ha hb hq)).2
  have hq2 : (1 - v q)^2 ≤ (1/4 : ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hp2 : (9/10 : ℝ)^2 ≤ (1 - v p)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hdiff := phase_diff_in hv ha hb (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hp)
  have hle := (le_abs_self _).trans hdiff
  linarith

private lemma slope_bound {u v : ℝ → ℝ} (hu : H1Interval D u) (hv : H1Interval D v)
    (henergy : EnergyOne D u v < 7/5) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100)
    (hlow : ∀ x ∈ Ioo a b, (1/10 : ℝ) ≤ v x) :
    |u b - u a| ≤ 240 := by
  let bound : ℝ → ℝ := fun x => 1 + 100 * density u v x
  have hbound : IntervalIntegrable bound volume a b :=
    intervalIntegrable_const.add ((restrict_interval (density_int hu hv) ha hab hb).const_mul 100)
  have hcmp (x : ℝ) (hx : x ∈ Ioo a b) : |deriv u x| ≤ bound x := by
    have hs : (1/10 : ℝ)^2 ≤ v x ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (hlow x hx) 2
    have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg (deriv u x))
    have hn := phase_nn v x
    have hnorm : |deriv u x| ^ 2 = deriv u x ^ 2 := sq_abs _
    unfold bound density
    unfold phase at hn
    nlinarith [sq_nonneg (|deriv u x| - 1)]
  have hac := ac_on hu ha hab hb
  have hint := hac.intervalIntegrable_deriv
  have hpoint : |∫ x in a..b, deriv u x| ≤ ∫ x in a..b, bound x := by
    apply abs_le.mpr
    constructor
    · have h := integral_mono_on_of_le_Ioo hab hint.neg hbound
        (fun x hx => (neg_le_abs _).trans (hcmp x hx))
      simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h
      linarith
    · exact integral_mono_on_of_le_Ioo hab hint hbound
        (fun x hx => (le_abs_self _).trans (hcmp x hx))
  rw [hac.integral_deriv_eq_sub] at hpoint
  have hsub := integral_subinterval_le (density_int hu hv) (density_nn u v) ha hab hb
  rw [energy_as_integral] at henergy
  dsimp only [bound] at hpoint
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((restrict_interval (density_int hu hv) ha hab hb).const_mul 100),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hpoint
  linarith

/-- At each middle point one side has phase bounded below by one tenth. -/
private lemma branches_at {u v : ℝ → ℝ} (hu : H1Interval D u) (hv : H1Interval D v)
    (henergy : EnergyOne D u v < 7/5) (hvD : ∀ x ∈ D, 0 ≤ v x ∧ v x ≤ 1)
    (hu0 : u 0 = 0) (hu100 : u 100 = 1000) (x : ℝ) (hx : x ∈ Middle) :
    u x ≤ 240 ∨ 760 ≤ u x := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx100 : x ≤ 100 := by linarith [hx.2]
  by_cases hleft : ∀ y ∈ Ioo 0 x, (1/10 : ℝ) ≤ v y
  · left
    have h := slope_bound hu hv henergy (le_refl 0) hx0 hx100 hleft
    rw [hu0, sub_zero] at h
    exact (le_abs_self _).trans h
  by_cases hright : ∀ y ∈ Ioo x 100, (1/10 : ℝ) ≤ v y
  · right
    have h := slope_bound hu hv henergy hx0 hx100 (le_refl 100) hright
    have := (le_abs_self _).trans h
    linarith
  push Not at hleft hright
  obtain ⟨p, hp, hpv⟩ := hleft
  obtain ⟨q, hq, hqv⟩ := hright
  have hl := phase_large hu hv henergy hvD (le_refl 0) hx100
    (show 25 ≤ x - 0 by linarith [hx.1]) hp hpv
  have hr := phase_large hu hv henergy hvD hx0 (le_refl 100)
    (show 25 ≤ 100 - x by linarith [hx.2]) hq hqv
  have hsplit := integral_add_adjacent_intervals
    (restrict_interval (phase_int hv) (le_refl 0) hx0 hx100)
    (restrict_interval (phase_int hv) hx0 hx100 (le_refl 100))
  have hall := integral_mono (by norm_num : (0 : ℝ) ≤ 100) (phase_int hv)
    (density_int hu hv) (phase_le_density u v)
  rw [energy_as_integral] at henergy
  linarith

/-- The left profile rises while the phase is zero. The right profile is its reflection
with the same boundary data. -/
private def cut : ℝ := 1/100

private def uLeft (x : ℝ) : ℝ := min (100000 * x) 1000

private def vLeft (x : ℝ) : ℝ := min (max (x - cut) 0) 1

private def reflect (x : ℝ) : ℝ := 100 - x

private def uRight (x : ℝ) : ℝ := 1000 - uLeft (reflect x)

private def vRight (x : ℝ) : ℝ := vLeft (reflect x)

private lemma lip_const_sub (c : ℝ) : LipschitzWith 1 (fun x : ℝ => c - x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show c - x - (c - y) = -(x - y) by ring, abs_neg]

private lemma uLeft_lip : LipschitzWith 100000 uLeft := by
  apply LipschitzWith.min_const
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [← mul_sub, abs_mul]
  norm_num

private lemma vLeft_lip : LipschitzWith 1 vLeft := by
  apply LipschitzWith.min_const
  apply LipschitzWith.max_const
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show x - cut - (y - cut) = x - y by ring]

private lemma uRight_lip : LipschitzWith 100000 uRight := by
  have hh : LipschitzWith (1 * (100000 * 1)) uRight :=
    (lip_const_sub 1000).comp (uLeft_lip.comp (lip_const_sub 100))
  simpa only [one_mul, mul_one] using hh

private lemma vRight_lip : LipschitzWith 1 vRight := by
  have hh : LipschitzWith (1 * 1) vRight := vLeft_lip.comp (lip_const_sub 100)
  simpa only [one_mul] using hh

private lemma vLeft_range (x : ℝ) : 0 ≤ vLeft x ∧ vLeft x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private lemma uLeft_high {x : ℝ} (hx : cut ≤ x) : uLeft x = 1000 := by
  unfold uLeft
  apply min_eq_right
  unfold cut at hx
  linarith

private lemma uRight_low {x : ℝ} (hx : cut ≤ reflect x) : uRight x = 0 := by
  simp [uRight, uLeft_high hx]

private lemma uLeft_deriv {x : ℝ} (hx : cut < x) : deriv uLeft x = 0 := by
  have h : uLeft =ᶠ[𝓝 x] fun _ => 1000 :=
    (eventually_gt_nhds hx).mono fun _ hy => uLeft_high hy.le
  rw [h.deriv_eq, deriv_const]

private lemma vLeft_zero {x : ℝ} (hx : x ≤ cut) : vLeft x = 0 := by
  simp [vLeft, max_eq_right (sub_nonpos.mpr hx)]

private lemma vLeft_affine {x : ℝ} (h₀ : cut ≤ x) (h₁ : x ≤ cut + 1) :
    vLeft x = x - cut := by
  simp [vLeft, max_eq_left (sub_nonneg.mpr h₀), min_eq_left (by linarith : x - cut ≤ 1)]

private lemma vLeft_one {x : ℝ} (hx : cut + 1 ≤ x) : vLeft x = 1 := by
  have h : 1 ≤ x - cut := by linarith
  exact min_eq_right (h.trans (le_max_left _ _))

private lemma vLeft_deriv_zero {x : ℝ} (hx : x < cut) : deriv vLeft x = 0 := by
  have h : vLeft =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_lt_nhds hx).mono fun _ hy => vLeft_zero hy.le
  rw [h.deriv_eq, deriv_const]

private lemma vLeft_deriv_affine {x : ℝ} (h₀ : cut < x) (h₁ : x < cut + 1) :
    deriv vLeft x = 1 := by
  have h : vLeft =ᶠ[𝓝 x] fun y => y - cut :=
    ((eventually_gt_nhds h₀).and (eventually_lt_nhds h₁)).mono fun _ hy =>
      vLeft_affine hy.1.le hy.2.le
  rw [h.deriv_eq, deriv_sub_const, deriv_id'']

private lemma vLeft_deriv_one {x : ℝ} (hx : cut + 1 < x) : deriv vLeft x = 0 := by
  have h : vLeft =ᶠ[𝓝 x] fun _ => 1 :=
    (eventually_gt_nhds hx).mono fun _ hy => vLeft_one hy.le
  rw [h.deriv_eq, deriv_const]

private lemma energy_left : EnergyOne D uLeft vLeft = cut + 4/3 := by
  have hc : (0 : ℝ) ≤ cut := by norm_num [cut]
  have hcc : cut ≤ cut + 1 := by linarith
  have h100 : cut + 1 ≤ 100 := by norm_num [cut]
  have hi := density_int (lipschitz_H1 uLeft_lip) (lipschitz_H1 vLeft_lip)
  have h0 := restrict_interval hi (le_refl 0) hc (hcc.trans h100)
  have h1 := restrict_interval hi hc hcc h100
  have h2 := restrict_interval hi (hc.trans hcc) h100 (le_refl 100)
  rw [energy_as_integral, ← integral_add_adjacent_intervals h0 (h1.trans h2),
    ← integral_add_adjacent_intervals h1 h2]
  have e0 : (∫ x in 0..cut, density uLeft vLeft x) = cut := by
    calc
      _ = ∫ _ in 0..cut, (1 : ℝ) := integral_congr_Ioo_of_le hc (fun x hx => by
        simp [density, vLeft_zero hx.2.le, vLeft_deriv_zero hx.2])
      _ = _ := by simp
  have e1 : (∫ x in cut..cut+1, density uLeft vLeft x) = 4/3 := by
    calc
      _ = ∫ x in cut..cut+1, 1 + (1 - (x - cut))^2 :=
        integral_congr_Ioo_of_le hcc (fun x hx => by
          simp [density, uLeft_deriv hx.1, vLeft_affine hx.1.le hx.2.le,
            vLeft_deriv_affine hx.1 hx.2])
      _ = ∫ x in (0 : ℝ)..1, 1 + (1 - x)^2 := by
        have he := integral_comp_sub_right (a := cut) (b := cut + 1)
          (fun x : ℝ => 1 + (1 - x)^2) cut
        rwa [sub_self, show cut + 1 - cut = 1 by ring] at he
      _ = _ := by
        have hf : Continuous (fun x : ℝ => (1 - x)^2) := by fun_prop
        rw [intervalIntegral.integral_add intervalIntegrable_const (hf.intervalIntegrable 0 1)]
        rw [integral_comp_sub_left (fun x : ℝ => x^2) 1]
        norm_num [intervalIntegral.integral_const, integral_pow]
  have e2 : (∫ x in cut+1..100, density uLeft vLeft x) = 0 := by
    calc
      _ = ∫ _ in cut+1..100, (0 : ℝ) := integral_congr_Ioo_of_le h100 (fun x hx => by
        have hx' : cut < x := by linarith [hx.1]
        simp [density, uLeft_deriv hx', vLeft_one hx.1.le, vLeft_deriv_one hx.1])
      _ = _ := by simp
  rw [e0, e1, e2, add_zero]

private lemma energy_right : EnergyOne D uRight vRight = EnergyOne D uLeft vLeft := by
  rw [energy_as_integral, energy_as_integral]
  calc
    _ = ∫ x in (0 : ℝ)..100, density uLeft vLeft (100 - x) := by
      apply integral_congr
      intro x _
      have hu : deriv uRight x = deriv uLeft (100 - x) := by
        change deriv (fun y => 1000 - (fun z => uLeft (100 - z)) y) x = _
        rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
      have hv : deriv vRight x = -deriv vLeft (100 - x) :=
        deriv_comp_const_sub vLeft 100 x
      simp only [density, hu, hv, vRight, reflect, neg_sq]
    _ = _ := by
      rw [integral_comp_sub_left (density uLeft vLeft) 100]
      norm_num

private lemma f_bdd (u : ℝ → ℝ) :
    BddBelow {r | ∃ v : ℝ → ℝ, H1Interval D v ∧
      (∀ᵐ x ∂(volume.restrict D), 0 ≤ v x ∧ v x ≤ 1) ∧ r = EnergyOne D u v} := by
  refine ⟨0, ?_⟩
  rintro r ⟨v, _, _, rfl⟩
  rw [energy_as_integral]
  exact integral_nonneg_of_forall (by norm_num) (density_nn u v)

private lemma low_left : FOne D uLeft ≤ cut + 4/3 := by
  rw [← energy_left]
  unfold FOne
  apply csInf_le (f_bdd uLeft)
  exact ⟨vLeft, lipschitz_H1 vLeft_lip, ae_of_all _ vLeft_range, rfl⟩

private lemma low_right : FOne D uRight ≤ cut + 4/3 := by
  rw [← energy_left, ← energy_right]
  unfold FOne
  apply csInf_le (f_bdd uRight)
  exact ⟨vRight, lipschitz_H1 vRight_lip, ae_of_all _ (fun x => vLeft_range (reflect x)), rfl⟩

private lemma f_witness {u : ℝ → ℝ} (h : FOne D u < 7/5) :
    ∃ v : ℝ → ℝ, H1Interval D v ∧ (∀ x ∈ D, 0 ≤ v x ∧ v x ≤ 1) ∧
      EnergyOne D u v < 7/5 := by
  have hzero : LipschitzWith 0 (fun _ : ℝ => (0 : ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    simp
  have hnonempty : {r | ∃ v : ℝ → ℝ, H1Interval D v ∧
      (∀ᵐ x ∂(volume.restrict D), 0 ≤ v x ∧ v x ≤ 1) ∧ r = EnergyOne D u v}.Nonempty :=
    ⟨_, fun _ => 0, lipschitz_H1 hzero, ae_of_all _ (fun _ => ⟨le_rfl, zero_le_one⟩), rfl⟩
  obtain ⟨r, ⟨v, hv, hae, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hnonempty h
  exact ⟨v, hv, range_on_D hv hae, hr⟩

private lemma smooth_D : SmoothBoundary D := by
  intro x hx
  rw [frontier_Ioo (by norm_num : (0 : ℝ) < 100)] at hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨1, one_pos, id, contDiff_id.contDiffOn, rfl, ?_, ?_⟩
    · intro h
      have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
      change fderiv ℝ id (0 : ℝ) 1 = 0 at hh
      rw [fderiv_apply_one_eq_deriv, deriv_id] at hh
      norm_num at hh
    · intro y hy
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
      change (0 < y ∧ y < 100) ↔ 0 < y
      exact ⟨And.left, fun h => ⟨h, by linarith [hy.2]⟩⟩
  · refine ⟨1, one_pos, reflect, (contDiff_const.sub contDiff_id).contDiffOn,
      by norm_num [reflect], ?_, ?_⟩
    · intro h
      have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
      change fderiv ℝ reflect (100 : ℝ) 1 = 0 at hh
      rw [fderiv_apply_one_eq_deriv] at hh
      change deriv (fun x : ℝ => 100 - x) 100 = 0 at hh
      rw [deriv_const_sub_id] at hh
      norm_num at hh
    · intro y hy
      rw [mem_ball, Real.dist_eq, abs_lt] at hy
      change (0 < y ∧ y < 100) ↔ 0 < 100 - y
      exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [hy.1], by linarith⟩⟩

private def IsLow (u : ℝ → ℝ) : Prop := ∀ x ∈ Middle, u x ≤ 240
private def IsHigh (u : ℝ → ℝ) : Prop := ∀ x ∈ Middle, 760 ≤ u x

private lemma classify {u : ℝ → ℝ} (hu : H1Interval D u)
    (henergy : FOne D u < 7/5) (hu0 : u 0 = 0) (hu100 : u 100 = 1000) :
    IsLow u ∨ IsHigh u := by
  obtain ⟨v, hv, hvD, henergy'⟩ := f_witness henergy
  have h := branches_at hu hv henergy' hvD hu0 hu100
  by_contra! hclass
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Middle, 240 < u x := by
    simpa [IsLow, not_le, and_assoc] using hclass.1
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Middle, u y < 760 := by
    simpa [IsHigh, not_le, and_assoc] using hclass.2
  have hlo := (h y hy).resolve_right (not_le.mpr hy')
  have hhi := (h x hx).resolve_left (not_le.mpr hx')
  have hc : ContinuousOn u Middle := (cont_on_J hu).mono (by
    apply Icc_subset_Icc <;> norm_num)
  obtain ⟨z, hz, hz'⟩ := isPreconnected_Icc.intermediate_value hy hx hc
    (show (500 : ℝ) ∈ Icc (u y) (u x) by exact ⟨by linarith, by linarith⟩)
  rcases h z hz with hzl | hzh <;> linarith

private lemma separated {u w : ℝ → ℝ} (hu : H1Interval D u) (hw : H1Interval D w)
    (hsep : ∀ x ∈ Middle, 1 ≤ (u x - w x)^2) :
    1 ≤ ∫ x in D, (u x - w x)^2 := by
  have hi := cont_integrable (((cont_on_J hu).sub (cont_on_J hw)).pow 2)
  have hm := integral_mono_on (by norm_num : (25 : ℝ) ≤ 75)
    (intervalIntegrable_const (c := (1 : ℝ)))
    (restrict_interval hi (by norm_num) (by norm_num) (by norm_num)) hsep
  have hsub := integral_subinterval_le hi (fun x => sq_nonneg (u x - w x))
    (a := 25) (b := 75) (by norm_num) (by norm_num) (by norm_num)
  rw [open_integral (by norm_num : (0 : ℝ) ≤ 100)] at hsub
  norm_num at hm
  change (∫ x in (25 : ℝ)..75, (u x - w x)^2) ≤ ∫ x in D, (u x - w x)^2 at hsub
  linarith

private lemma no_path : ¬ OneDimension := by
  classical
  intro h
  have huL0 : uLeft 0 = 0 := by norm_num [uLeft]
  have huL100 : uLeft 100 = 1000 := uLeft_high (by norm_num [cut])
  have huR0 : uRight 0 = 0 := by simp [uRight, reflect, huL100]
  have huR100 : uRight 100 = 1000 := by simp [uRight, reflect, huL0]
  have htrace : EqOn uRight uLeft (frontier D) := by
    rw [frontier_Ioo (by norm_num : (0 : ℝ) < 100)]
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [huR0, huL0]
    · rw [huR100, huL100]
  obtain ⟨a, ha0, ha1, hcont, hH1, hpath⟩ := h D isOpen_Ioo (isBounded_Ioo _ _)
    smooth_D uLeft uRight uLeft (lipschitz_H1 uLeft_lip) (lipschitz_H1 uRight_lip)
    (lipschitz_H1 uLeft_lip) (fun _ _ => rfl) htrace
  have hfirst : IsHigh (a 0) := by
    intro x hx
    rw [ha0 (in_middle x hx), uLeft_high (by linarith [hx.1, show cut = 1/100 from rfl])]
    norm_num
  have hlast : IsLow (a 1) := by
    intro x hx
    rw [ha1 (in_middle x hx), uRight_low (by unfold reflect cut; linarith [hx.2])]
    norm_num
  have haClass (t : Time) : IsLow (a t) ∨ IsHigh (a t) := by
    by_cases h0 : t = 0
    · exact Or.inr (h0.symm ▸ hfirst)
    by_cases h1 : t = 1
    · exact Or.inl (h1.symm ▸ hlast)
    have ht : (t : ℝ) ∈ Ioo 0 1 := by
      constructor
      · exact lt_of_le_of_ne t.property.1 (fun he => h0 (Subtype.ext he.symm))
      · exact lt_of_le_of_ne t.property.2 (fun he => h1 (Subtype.ext he))
    obtain ⟨htr, hF⟩ := hpath t ht
    have hBd := max_le low_left low_right
    have hSmall : cut + 4/3 < (7/5 : ℝ) := by norm_num [cut]
    apply classify (hH1 t) (hF.trans_lt (hBd.trans_lt hSmall))
    · exact (htr (by rw [frontier_Ioo (by norm_num : (0 : ℝ) < 100)]; simp)).trans huL0
    · exact (htr (by rw [frontier_Ioo (by norm_num : (0 : ℝ) < 100)]; simp)).trans huL100
  -- The two possible ranges on the middle interval are separated in L².
  let label (t : Time) : Bool := if IsLow (a t) then false else true
  have hlocal : IsLocallyConstant label := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨δ, hδ, hclose⟩ := hcont t 1 one_pos
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hst := hclose s (mem_ball.mp hs)
    have hclose' : IsLow (a s) ↔ IsLow (a t) := by
      constructor
      · intro hsl
        refine (haClass t).resolve_right fun hth => ?_
        apply (not_le.mpr hst)
        refine separated (hH1 s) (hH1 t) fun x hx => ?_
        have := hsl x hx
        have := hth x hx
        nlinarith [sq_nonneg (a s x - a t x + 1)]
      · intro htl
        refine (haClass s).resolve_right fun hsh => ?_
        apply (not_le.mpr hst)
        refine separated (hH1 s) (hH1 t) fun x hx => ?_
        have := htl x hx
        have := hsh x hx
        nlinarith [sq_nonneg (a s x - a t x - 1)]
    change label s = label t
    simp only [label, hclose']
  have : PreconnectedSpace Time := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hlabels := hlocal.apply_eq_of_preconnectedSpace 0 1
  have hnot : ¬ IsLow (a 0) := by
    intro hlow
    have hx : (50 : ℝ) ∈ Middle := by constructor <;> norm_num
    linarith [hlow 50 hx, hfirst 50 hx]
  simp [label, hnot, hlast] at hlabels

end
end OMA.P_mo_225285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225285.main) :=
  fun h => OMA.P_mo_225285.no_path h.1

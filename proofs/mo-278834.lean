import OMAStatements.S_mo_278834

namespace OMA.Lorentz278834

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open OMA.S_mo_278834

noncomputable section

private def base : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma base_zero : base 0 = 1 :=
  base.one_of_mem_closedBall (Metric.mem_closedBall_self base.rIn_pos.le)

private lemma base_one : base 1 = 0 :=
  base.zero_of_le_dist (by norm_num [base, Real.dist_eq])

private lemma base_bound (x : ℝ) : ‖base x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg base.nonneg]
  exact base.le_one

private lemma deriv_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, ‖deriv (⇑base) x‖ ≤ D := by
  have hc : ContDiff ℝ 1 (⇑base) := base.contDiff
  obtain ⟨D, hD⟩ := base.hasCompactSupport.deriv.exists_bound_of_continuous
    (hc.continuous_deriv le_rfl)
  exact ⟨D, (norm_nonneg _).trans (hD 0), hD⟩

private def center (n : ℕ) : ℝ := 3 * (n : ℝ)

private def rate (β : ℝ) (n : ℕ) : ℝ := ((4 : ℝ) ^ n) ^ β⁻¹

private def width (β : ℝ) (n : ℕ) : ℝ := Real.exp (-(rate β n + 2))

private lemma width_pos (β : ℝ) (n : ℕ) : 0 < width β n := Real.exp_pos _

private lemma width_le (β : ℝ) (n : ℕ) : width β n ≤ 1 / 2 := by
  have hr : 0 ≤ rate β n := by unfold rate; positivity
  unfold width
  have he : Real.exp (-(rate β n + 2)) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith)
  apply he.trans
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.add_one_le_exp (2 : ℝ)
  norm_num at *
  linarith

private def height (β : ℝ) (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n * Real.sqrt (width β n)

private lemma height_pos (β : ℝ) (n : ℕ) : 0 < height β n := by
  unfold height
  exact mul_pos (by positivity) (Real.sqrt_pos.2 (width_pos _ _))

private def box (β : ℝ) (n : ℕ) : Set ℝ :=
  Icc (center n - width β n) (center n + width β n)

private def bump (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  height β n * base ((x - center n) / width β n)

private lemma bump_smooth (β : ℝ) (n : ℕ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (bump β n) := by
  exact contDiff_const.mul (base.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma bump_center (β : ℝ) (n : ℕ) : bump β n (center n) = height β n := by
  simp [bump, base_zero]

private lemma bump_end (β : ℝ) (n : ℕ) : bump β n (center n + width β n) = 0 := by
  simp [bump, base_one, (width_pos β n).ne']

private lemma bump_zero_of_out {β : ℝ} {n : ℕ} {x : ℝ} (hx : x ∉ box β n) :
    bump β n x = 0 := by
  have hn : width β n ≤ |x - center n| := by
    rw [box, mem_Icc, not_and_or] at hx
    rcases hx with hx | hx
    · have hh : x - center n ≤ 0 := by linarith [not_le.mp hx, width_pos β n]
      rw [abs_of_nonpos hh]
      linarith [not_le.mp hx]
    · have hh : 0 ≤ x - center n := by linarith [not_le.mp hx, width_pos β n]
      rw [abs_of_nonneg hh]
      linarith [not_le.mp hx]
  have he : base ((x - center n) / width β n) = 0 := by
    apply base.zero_of_le_dist
    change 1 ≤ dist ((x - center n) / width β n) 0
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (width_pos β n)]
    exact (one_le_div (width_pos β n)).2 hn
  rw [bump, he, mul_zero]

private lemma bump_deriv_zero_of_out {β : ℝ} {n : ℕ} {x : ℝ} (hx : x ∉ box β n) :
    deriv (bump β n) x = 0 := by
  have he : bump β n =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact bump_zero_of_out hy
  rw [he.deriv_eq, deriv_const]

private lemma bump_bound (β : ℝ) (n : ℕ) (x : ℝ) : ‖bump β n x‖ ≤ height β n := by
  rw [bump, norm_mul, Real.norm_of_nonneg (height_pos β n).le]
  exact mul_le_of_le_one_right (height_pos β n).le (base_bound _)

private lemma bump_deriv_formula (β : ℝ) (n : ℕ) (x : ℝ) :
    deriv (bump β n) x =
      height β n * deriv (⇑base) ((x - center n) / width β n) * (width β n)⁻¹ := by
  have h₀ : HasDerivAt (fun y : ℝ => (y - center n) / width β n) ((width β n)⁻¹) x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const (center n)).div_const (width β n)
  have hbase : ContDiff ℝ 1 (⇑base) := base.contDiff
  have h₁ := ((hbase.differentiable one_ne_zero).differentiableAt
    (x := (x - center n) / width β n)).hasDerivAt.comp x h₀
  unfold bump
  simpa only [Function.comp_def, mul_assoc] using (h₁.const_mul (height β n)).deriv

private lemma boxes_separate {β : ℝ} {i j : ℕ} {x : ℝ}
    (hi : x ∈ box β i) (hj : x ∈ box β j) : i = j := by
  have hi' : center i - width β i ≤ x ∧ x ≤ center i + width β i := hi
  have hj' : center j - width β j ≤ x ∧ x ≤ center j + width β j := hj
  rcases lt_trichotomy i j with h | h | h
  · have hgap : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    unfold center at hi' hj'
    linarith [hi'.2, hj'.1, width_le β i, width_le β j]
  · exact h
  · have hgap : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    unfold center at hi' hj'
    linarith [hj'.2, hi'.1, width_le β i, width_le β j]

private def f (β : ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, bump β n x

private lemma f_local (β : ℝ) (x : ℝ) :
    ∃ N : ℕ, (f β =ᶠ[𝓝 x] fun y => ∑ n ∈ Finset.range N, bump β n y) ∧
      ∀ n, N ≤ n → x ∉ box β n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 x + 1)
  have hN₀ : 0 ≤ (N : ℝ) := by positivity
  have hN₁ : x < (N : ℝ) - 1 := by linarith [le_max_right 0 x]
  have hout (y : ℝ) (hy : y < (N : ℝ) - 1) (n : ℕ) (hn : N ≤ n) :
      y ∉ box β n := by
    intro h
    have hl : center n - width β n ≤ y := h.1
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    unfold center at hl
    linarith [width_le β n]
  refine ⟨N, ?_, fun n hn => hout x hN₁ n hn⟩
  filter_upwards [Iio_mem_nhds hN₁] with y hy
  apply tsum_eq_sum
  intro n hn
  exact bump_zero_of_out (hout y hy _ (by simpa using hn))

private lemma f_smooth (β : ℝ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (f β) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨N, he, _⟩ := f_local β x
  exact (ContDiff.sum fun i _ => bump_smooth β i).contDiffAt.congr_of_eventuallyEq he

private lemma f_finite_sums (β : ℝ) (x : ℝ) :
    ∃ N : ℕ,
      f β x = ∑ n ∈ Finset.range N, bump β n x ∧
      deriv (f β) x = ∑ n ∈ Finset.range N, deriv (bump β n) x ∧
      ∀ n, N ≤ n → x ∉ box β n := by
  obtain ⟨N, he, hout⟩ := f_local β x
  refine ⟨N, he.eq_of_nhds, ?_, hout⟩
  rw [he.deriv_eq, deriv_fun_sum]
  exact fun i _ => ((bump_smooth β i).differentiable (by simp)).differentiableAt

private lemma f_eq_bump {β : ℝ} {n : ℕ} {x : ℝ} (hx : x ∈ box β n) :
    f β x = bump β n x ∧ deriv (f β) x = deriv (bump β n) x := by
  obtain ⟨N, h₁, h₂, hout⟩ := f_finite_sums β x
  have hn : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge fun he => hout n he hx)
  have huniq (i : ℕ) (hi : i ≠ n) : x ∉ box β i := fun h => hi (boxes_separate h hx)
  exact ⟨h₁.trans (Finset.sum_eq_single_of_mem n hn fun i _ hi => bump_zero_of_out (huniq i hi)),
    h₂.trans (Finset.sum_eq_single_of_mem n hn fun i _ hi => bump_deriv_zero_of_out (huniq i hi))⟩

private lemma f_eq_zero {β x : ℝ} (hx : ∀ n, x ∉ box β n) :
    f β x = 0 ∧ deriv (f β) x = 0 := by
  obtain ⟨N, h₁, h₂, _⟩ := f_finite_sums β x
  exact ⟨h₁.trans (Finset.sum_eq_zero fun i _ => bump_zero_of_out (hx i)),
    h₂.trans (Finset.sum_eq_zero fun i _ => bump_deriv_zero_of_out (hx i))⟩

private lemma sqrt_tsum_le (a : ℕ → ℝ≥0∞) :
    (∑' i, a i) ^ (1 / 2 : ℝ) ≤ ∑' i, (a i) ^ (1 / 2 : ℝ) := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two, pow_two, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro i
  have h : a i = (a i) ^ (1 / 2 : ℝ) * (a i) ^ (1 / 2 : ℝ) := by
    rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  conv_lhs => rw [h]
  gcongr
  exact ENNReal.le_tsum i

private lemma lorentz_on_boxes (v : ℝ → ℝ) (hc : Continuous v) (I : ℕ → Set ℝ)
    (A : ℕ → ℝ)
    (hout : ∀ x, (∀ i, x ∉ I i) → v x = 0)
    (hin : ∀ i x, x ∈ I i → ‖v x‖ ≤ A i)
    (hsum : (∑' i, ENNReal.ofReal (A i) * (volume (I i)) ^ (1 / 2 : ℝ)) < ∞) :
    LorentzMem volume 2 1 v := by
  refine ⟨hc.measurable.aemeasurable, ?_⟩
  simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  let B (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
    (Iio (A i)).indicator (fun _ => (volume (I i)) ^ (1 / 2 : ℝ)) t
  have hb (i : ℕ) : Measurable (B i) := measurable_const.indicator measurableSet_Iio
  have hdom : (∫⁻ t in Ioi (0 : ℝ), (volume {x | t < ‖v x‖}) ^ (1 / 2 : ℝ)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ∑' i, B i t := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let J (i : ℕ) : Set ℝ := if t < A i then I i else ∅
    have hsub : {x | t < ‖v x‖} ⊆ ⋃ i, J i := by
      intro x hx
      by_cases hex : ∃ i, x ∈ I i
      · obtain ⟨i, hi⟩ := hex
        refine mem_iUnion.mpr ⟨i, ?_⟩
        have hA : t < A i := hx.trans_le (hin i x hi)
        simpa only [J, if_pos hA] using hi
      · have hzero : v x = 0 := hout x (fun i hi => hex ⟨i, hi⟩)
        have hx' : t < ‖v x‖ := hx
        rw [hzero, norm_zero] at hx'
        exact (not_lt_of_ge ht.le hx').elim
    refine (ENNReal.rpow_le_rpow ((measure_mono hsub).trans (measure_iUnion_le J)) (by norm_num)).trans ?_
    refine (sqrt_tsum_le (fun i => volume (J i))).trans ?_
    apply ENNReal.tsum_le_tsum
    intro i
    by_cases hi : t < A i
    · simp [J, B, hi]
    · simp [J, B, hi, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  apply hdom.trans_lt
  rw [lintegral_tsum (fun i => (hb i).aemeasurable)]
  have he (i : ℕ) : (∫⁻ t in Ioi (0 : ℝ), B i t) =
      ENNReal.ofReal (A i) * (volume (I i)) ^ (1 / 2 : ℝ) := by
    dsimp only [B]
    rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    rw [show Iio (A i) ∩ Ioi 0 = Ioo 0 (A i) by ext x; simp [and_comm],
      Real.volume_Ioo, sub_zero, mul_comm]
  simp_rw [he]
  exact hsum

private def upper (β D : ℝ) (n : ℕ) : ℝ :=
  (D + 1) * height β n / width β n

private lemma upper_nonneg (β D : ℝ) (hD : 0 ≤ D) (n : ℕ) : 0 ≤ upper β D n :=
  div_nonneg (mul_nonneg (by linarith) (height_pos β n).le) (width_pos β n).le

private lemma bump_le_upper (β D : ℝ) (hD : 0 ≤ D) (n : ℕ) (x : ℝ) :
    ‖bump β n x‖ ≤ upper β D n := by
  apply (bump_bound β n x).trans
  unfold upper
  apply (le_div_iff₀ (width_pos β n)).2
  have hw := width_le β n
  calc
    height β n * width β n ≤ height β n * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (height_pos β n).le
    _ ≤ (D + 1) * height β n := by nlinarith [mul_nonneg hD (height_pos β n).le]

private lemma deriv_le_upper (β D : ℝ) (hD : 0 ≤ D) (h : ∀ t, ‖deriv (⇑base) t‖ ≤ D)
    (n : ℕ) (x : ℝ) : ‖deriv (bump β n) x‖ ≤ upper β D n := by
  rw [bump_deriv_formula, norm_mul, norm_mul, Real.norm_of_nonneg (height_pos β n).le,
    norm_inv, Real.norm_of_nonneg (width_pos β n).le, upper, div_eq_mul_inv]
  have h' := h ((x - center n) / width β n)
  have h'' : height β n * D ≤ (D + 1) * height β n := by
    nlinarith [height_pos β n]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h' (height_pos β n).le).trans h'') (inv_nonneg.mpr (width_pos β n).le)

private lemma measure_box (β : ℝ) (n : ℕ) :
    volume (box β n) = ENNReal.ofReal (2 * width β n) := by
  rw [box, Real.volume_Icc]
  congr 1
  ring

private lemma box_scale (β : ℝ) (n : ℕ) :
    (volume (box β n)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * Real.sqrt (width β n)) := by
  rw [measure_box, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (width_pos β n).le) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  gcongr
  norm_num

private lemma mass_sum (β D : ℝ) (hD : 0 ≤ D) :
    (∑' n, ENNReal.ofReal (upper β D n) * (volume (box β n)) ^ (1 / 2 : ℝ)) < ∞ := by
  let h (n : ℕ) := 2 * (D + 1) * (1 / 2 : ℝ) ^ n
  have hpos (n : ℕ) : 0 ≤ h n := by dsimp [h]; positivity
  have hsum : Summable h := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left
    (2 * (D + 1))
  have hb (n : ℕ) : upper β D n * (2 * Real.sqrt (width β n)) = h n := by
    unfold upper height h
    have hw := width_pos β n
    have hs := Real.sq_sqrt hw.le
    field_simp
    nlinarith [congrArg (fun t : ℝ => (D+1) * (1/2 : ℝ)^n * t) hs]
  calc
    _ ≤ ∑' n, ENNReal.ofReal (h n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have he : ENNReal.ofReal (upper β D n) * ENNReal.ofReal (2 * Real.sqrt (width β n)) =
          ENNReal.ofReal (h n) := by
        rw [← ENNReal.ofReal_mul (upper_nonneg β D hD n), hb n]
      rw [← he]
      gcongr
      exact box_scale β n
    _ < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hpos hsum]
      exact ENNReal.ofReal_lt_top

private lemma lorentz_both (β : ℝ) :
    LorentzMem volume 2 1 (f β) ∧ LorentzMem volume 2 1 (deriv (f β)) := by
  obtain ⟨D, hD, hb⟩ := deriv_bound
  have hderiv : Continuous (deriv (f β)) :=
    ((f_smooth β).of_le (by simp : (1 : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat))).continuous_deriv le_rfl
  refine ⟨lorentz_on_boxes _ (f_smooth β).continuous _ _ (fun x h => (f_eq_zero h).1) ?_
      (mass_sum β D hD),
    lorentz_on_boxes _ hderiv _ _ (fun x h => (f_eq_zero h).2) ?_ (mass_sum β D hD)⟩
  · intro i x h
    rw [(f_eq_bump h).1]
    exact bump_le_upper β D hD i x
  · intro i x h
    rw [(f_eq_bump h).2]
    exact deriv_le_upper β D hD hb i x

private lemma f_weak (β : ℝ) :
    WeakPartial volume (1 : ℝ) (f β) (deriv (f β)) := by
  intro φ hs hcp
  have hf₁ : ContDiff ℝ 1 (f β) := (f_smooth β).of_le (by simp)
  have hφ₁ : ContDiff ℝ 1 φ := hs.of_le (by simp)
  have hf := hf₁.differentiable one_ne_zero
  have hφ := hφ₁.differentiable one_ne_zero
  simp_rw [fderiv_apply_one_eq_deriv]
  apply integral_mul_deriv_eq_deriv_mul_of_integrable
  · exact fun x _ => (hf x).hasDerivAt
  · exact fun x _ => (hφ x).hasDerivAt
  · exact (hf₁.continuous.mul (hφ₁.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hcp.deriv.mul_left
  · exact ((hf₁.continuous_deriv le_rfl).mul hφ₁.continuous).integrable_of_hasCompactSupport
      hcp.mul_left
  · exact (hf₁.continuous.mul hφ₁.continuous).integrable_of_hasCompactSupport hcp.mul_left

private def family (β : ℝ) (l : List (Fin 1)) : ℝ → ℝ :=
  if l = [] then f β else deriv (f β)

private lemma family_in (β : ℝ) :
    SobolevLorentz volume (OrthonormalBasis.singleton (Fin 1) ℝ) 1 2 1 (family β) := by
  have hf₁ : ContDiff ℝ 1 (f β) := (f_smooth β).of_le (by simp)
  have hm := lorentz_both β
  refine ⟨?_, ?_⟩
  · intro l hl
    unfold family
    split
    · exact ⟨hf₁.continuous.locallyIntegrable, hm.1⟩
    · exact ⟨(hf₁.continuous_deriv le_rfl).locallyIntegrable, hm.2⟩
  · intro l i hl
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    change WeakPartial volume ((OrthonormalBasis.singleton (Fin 1) ℝ) i) (family β []) (family β [i])
    rw [OrthonormalBasis.singleton_apply]
    simpa [family] using f_weak β

private lemma log_grows (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    (Real.log (width β n)⁻¹) ^ β ≥ (4 : ℝ) ^ n := by
  rw [width, Real.log_inv, Real.log_exp, neg_neg]
  have hrate : 0 ≤ rate β n := by unfold rate; positivity
  have he : (rate β n) ^ β = (4 : ℝ) ^ n := by
    unfold rate
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  rw [← he]
  exact Real.rpow_le_rpow hrate (by linarith) hβ.le

private lemma no_log (β : ℝ) (hβ : 0 < β) : ¬ LogHolder (1 / 2) β (f β) := by
  intro h
  obtain ⟨M, hM, hcontrol⟩ := h.2 (1 / 2) (by norm_num) (by norm_num)
  have bound (n : ℕ) : (2 : ℝ)^n ≤ M := by
    have hd : dist (center n) (center n + width β n) = width β n := by
      rw [Real.dist_eq, show center n - (center n + width β n) = -(width β n) by ring,
        abs_neg, abs_of_pos (width_pos β n)]
    have hin₁ : center n ∈ box β n := ⟨by linarith [width_pos β n], by linarith [width_pos β n]⟩
    have hin₂ : center n + width β n ∈ box β n := ⟨by linarith [width_pos β n], le_rfl⟩
    have h₁ := (f_eq_bump hin₁).1.trans (bump_center β n)
    have h₂ := (f_eq_bump hin₂).1.trans (bump_end β n)
    have hh := hcontrol _ _ (hd.symm ▸ width_pos β n) (hd.symm ▸ width_le β n)
    rw [hd, h₁, h₂, sub_zero, abs_of_pos (height_pos β n), ← Real.sqrt_eq_rpow, height] at hh
    have hc : (1 / 2 : ℝ)^n * (Real.log (width β n)⁻¹)^β ≤ M := by
      apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 (width_pos β n))
      simpa only [mul_right_comm] using hh
    calc
      (2 : ℝ)^n = (1 / 2 : ℝ)^n * (4 : ℝ)^n := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 2 : ℝ)^n * (Real.log (width β n)⁻¹)^β :=
        mul_le_mul_of_nonneg_left (log_grows β hβ n) (by positivity)
      _ ≤ M := hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  exact (not_lt_of_ge (bound n)) hn

end

end OMA.Lorentz278834

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278834.main) := by
  intro h
  open OMA.Lorentz278834 in
  obtain ⟨β, hβ, h⟩ := h 1 (by decide) ℝ MeasureTheory.volume
    (OrthonormalBasis.singleton (Fin 1) ℝ) 1 0 2 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  open OMA.Lorentz278834 in
  obtain ⟨v, he, hv⟩ := h (family β) (family_in β) [] rfl
  open OMA.Lorentz278834 in
  have he' : v = f β := (hv.1.ae_eq_iff_eq MeasureTheory.volume (f_smooth β).continuous).mp he
  rw [he'] at hv
  exact OMA.Lorentz278834.no_log β hβ hv

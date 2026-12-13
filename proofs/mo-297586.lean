import OMAStatements.S_mo_297586

namespace OMA.S_mo_297586.Proof

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff BigOperators
open OMA.S_mo_297586

private noncomputable abbrev eVec {n : ℕ} (i : Fin n) : Space n :=
  EuclideanSpace.basisFun (Fin n) ℝ i

private lemma eVec_apply {n : ℕ} (i j : Fin n) :
    (eVec i).ofLp j = if j = i then 1 else 0 := by
  simp [eVec, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma norm_eVec {n : ℕ} (i : Fin n) : ‖eVec i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i

-- Directional derivative along eVec i for a C^∞ function on an open set
private lemma hasDerivAt_line {n : ℕ} {f : Space n → ℝ} {s : Set (Space n)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (i : Fin n) {x : Space n} {t : ℝ} (hxt : x + t • eVec i ∈ s) :
    HasDerivAt (fun u : ℝ => f (x + u • eVec i)) (partialD i f (x + t • eVec i)) t := by
  have hdiff : DifferentiableAt ℝ f (x + t • eVec i) :=
    (hf.contDiffAt (hs.mem_nhds hxt)).differentiableAt (by simp)
  have hline : HasDerivAt (fun u : ℝ => x + u • eVec i) (eVec i) t := by
    simpa using ((hasDerivAt_id t).smul_const (eVec i)).const_add x
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hline

private lemma contDiffOn_partialD {n : ℕ} {f : Space n → ℝ} {s : Set (Space n)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (i : Fin n) : ContDiffOn ℝ ∞ (partialD i f) s := by
  intro x hx
  have hca : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hs.mem_nhds hx)
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hca.fderiv_right (m := ∞) (by simp)
  have hev : ContDiffAt ℝ ∞ (fun L : Space n →L[ℝ] ℝ => L (eVec i)) (fderiv ℝ f x) :=
    (ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.contDiffAt
  exact (hev.comp x hfd).contDiffWithinAt

-- Step 1: Maximum principle with cosh barrier
private noncomputable def barrier {n : ℕ} (κ : ℝ) (x₀ x : Space n) : ℝ :=
  ∏ i : Fin n, Real.cosh (κ * (x.ofLp i - x₀.ofLp i))

private lemma barrier_pos {n : ℕ} (κ : ℝ) (x₀ x : Space n) : 0 < barrier κ x₀ x :=
  Finset.prod_pos fun _ _ => Real.cosh_pos _

private lemma barrier_self {n : ℕ} (κ : ℝ) (x₀ : Space n) : barrier κ x₀ x₀ = 1 := by
  simp [barrier]

private lemma barrier_continuous {n : ℕ} (κ : ℝ) (x₀ : Space n) : Continuous (barrier κ x₀) := by
  unfold barrier
  refine continuous_finsetProd _ fun i _ => ?_
  have hcoord : Continuous (fun x : Space n => x.ofLp i) :=
    (EuclideanSpace.proj i).continuous
  exact Real.continuous_cosh.comp (continuous_const.mul (hcoord.sub continuous_const))

private lemma barrier_line {n : ℕ} (κ : ℝ) (x₀ x : Space n) (i : Fin n) (t : ℝ) :
    barrier κ x₀ (x + t • eVec i) =
      (∏ j ∈ Finset.univ.erase i, Real.cosh (κ * (x.ofLp j - x₀.ofLp j))) *
        Real.cosh (κ * (x.ofLp i + t - x₀.ofLp i)) := by
  unfold barrier
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji]
  · simp

private lemma hasDerivAt_barrier_line {n : ℕ} (κ : ℝ) (x₀ x : Space n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => barrier κ x₀ (x + u • eVec i))
      ((∏ j ∈ Finset.univ.erase i, Real.cosh (κ * (x.ofLp j - x₀.ofLp j))) *
        (Real.sinh (κ * (x.ofLp i + t - x₀.ofLp i)) * κ)) t := by
  have heq : (fun u : ℝ => barrier κ x₀ (x + u • eVec i)) =
      fun u => (∏ j ∈ Finset.univ.erase i, Real.cosh (κ * (x.ofLp j - x₀.ofLp j))) *
        Real.cosh (κ * (x.ofLp i + u - x₀.ofLp i)) := by
    ext u; exact barrier_line κ x₀ x i u
  rw [heq]
  have hlin : HasDerivAt (fun u : ℝ => κ * (x.ofLp i + u - x₀.ofLp i)) κ t := by
    have h1 : HasDerivAt (fun u : ℝ => x.ofLp i + u - x₀.ofLp i) 1 t := by
      simpa using ((hasDerivAt_id t).const_add (x.ofLp i)).sub_const (x₀.ofLp i)
    simpa using h1.const_mul κ
  exact (hlin.cosh).const_mul _

private lemma hasDerivAt_barrier_line2 {n : ℕ} (κ : ℝ) (x₀ x : Space n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun u : ℝ =>
        (∏ j ∈ Finset.univ.erase i, Real.cosh (κ * (x.ofLp j - x₀.ofLp j))) *
          (Real.sinh (κ * (x.ofLp i + u - x₀.ofLp i)) * κ))
      (κ ^ 2 * barrier κ x₀ (x + t • eVec i)) t := by
  have hlin : HasDerivAt (fun u : ℝ => κ * (x.ofLp i + u - x₀.ofLp i)) κ t := by
    have h1 : HasDerivAt (fun u : ℝ => x.ofLp i + u - x₀.ofLp i) 1 t := by
      simpa using ((hasDerivAt_id t).const_add (x.ofLp i)).sub_const (x₀.ofLp i)
    simpa using h1.const_mul κ
  have h := ((hlin.sinh).mul_const κ).const_mul
    (∏ j ∈ Finset.univ.erase i, Real.cosh (κ * (x.ofLp j - x₀.ofLp j)))
  have hval : (∏ j ∈ Finset.univ.erase i, Real.cosh (κ * (x.ofLp j - x₀.ofLp j))) *
      (Real.cosh (κ * (x.ofLp i + t - x₀.ofLp i)) * κ * κ) =
      κ ^ 2 * barrier κ x₀ (x + t • eVec i) := by
    rw [barrier_line]; ring
  rw [← hval]
  exact h

-- At a local maximum of f / g on an open set, if f > 0 and g > 0, then (f/g)'' ≤ 0 along eVec i,
-- yielding partialD i (partialD i f) y ≤ (g''(0) / g(0)) * f y
private lemma max_quotient_second_deriv {g1 g2 : ℝ → ℝ} {g1' g1'' g2' g2'' : ℝ}
    (hg1_1 : HasDerivAt g1 g1' 0)
    (hg1_2 : HasDerivAt (deriv g1) g1'' 0)
    (hg1_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g1 t)
    (hg2_1 : HasDerivAt g2 g2' 0)
    (hg2_2 : HasDerivAt (deriv g2) g2'' 0)
    (hg2_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g2 t)
    (hg2_pos : 0 < g2 0)
    (hmax : IsLocalMax (fun t => g1 t / g2 t) 0) :
    g1'' * g2 0 ≤ g1 0 * g2'' := by
  have hq_d1 : HasDerivAt (fun t => g1 t / g2 t) ((g1' * g2 0 - g1 0 * g2') / (g2 0) ^ 2) 0 :=
    hg1_1.div hg2_1 hg2_pos.ne'
  have hcrit : (g1' * g2 0 - g1 0 * g2') / (g2 0) ^ 2 = 0 := hmax.hasDerivAt_eq_zero hq_d1
  have hcrit' : g1' * g2 0 = g1 0 * g2' := by
    have hne : (g2 0) ^ 2 ≠ 0 := pow_ne_zero 2 hg2_pos.ne'
    have := (div_eq_zero_iff.mp hcrit).resolve_right hne
    linarith
  -- Consider h(t) = g1(t) * g2(0) - g1(0) * g2(t), which has a local max at 0 with h(0) = 0 and h'(0) = 0
  let h : ℝ → ℝ := fun t => g1 t * g2 0 - g1 0 * g2 t
  have hh_max : IsLocalMax h 0 := by
    have hg2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g2 t :=
      hg2_1.continuousAt.eventually (Ioi_mem_nhds hg2_pos)
    filter_upwards [hmax, hg2_ev] with t ht hpos
    dsimp only [h]
    have hmul : g1 t * g2 0 ≤ g1 0 * g2 t := by
      have h1 := (div_le_div_iff₀ hpos hg2_pos).mp ht
      linarith
    linarith
  have hh1 : HasDerivAt h 0 0 := by
    have h1 := (hg1_1.mul_const (g2 0)).sub (hg2_1.const_mul (g1 0))
    have hval : g1' * g2 0 - g1 0 * g2' = 0 := by linarith
    rw [hval] at h1
    exact h1
  have hdh_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv h t = deriv g1 t * g2 0 - g1 0 * deriv g2 t := by
    filter_upwards [hg1_d, hg2_d] with t ht1 ht2
    exact ((ht1.hasDerivAt.mul_const (g2 0)).sub (ht2.hasDerivAt.const_mul (g1 0))).deriv
  have hh2 : HasDerivAt (deriv h) (g1'' * g2 0 - g1 0 * g2'') 0 := by
    have h1 := (hg1_2.mul_const (g2 0)).sub (hg2_2.const_mul (g1 0))
    exact h1.congr_of_eventuallyEq hdh_ev
  -- If g1'' * g2 0 - g1 0 * g2'' > 0, then h'(t) > 0 for small t > 0, so h(t) > h(0), contradicting hh_max
  by_contra hlt
  push Not at hlt
  have hpos : 0 < g1'' * g2 0 - g1 0 * g2'' := by linarith
  have hdh0 : deriv h 0 = 0 := hh1.deriv
  have hslope := hasDerivAt_iff_tendsto_slope.mp hh2
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv h t := by
    have hlim : Tendsto (slope (deriv h) 0) (𝓝[>] 0) (𝓝 (g1'' * g2 0 - g1 0 * g2'')) :=
      hslope.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
    filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, hdh0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).mp ht
  have hev_h : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t ≤ h 0 :=
    hh_max.filter_mono nhdsWithin_le_nhds
  have hev_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h t := by
    filter_upwards [hg1_d, hg2_d] with t ht1 ht2
    exact (ht1.mul_const (g2 0)).sub (ht2.const_mul (g1 0))
  obtain ⟨δ, hδ, hδ_pos, hδ_max, hδ_diff⟩ : ∃ δ > 0,
      (∀ t ∈ Ioo 0 δ, 0 < deriv h t) ∧ (∀ t ∈ Ioo 0 δ, h t ≤ h 0) ∧
      (∀ t ∈ Icc 0 δ, DifferentiableAt ℝ h t) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos hev_h
    rw [Metric.eventually_nhds_iff] at hev_diff
    obtain ⟨δ1, hδ1, h1⟩ := hev_pos
    obtain ⟨δ2, hδ2, h2⟩ := hev_h
    obtain ⟨δ3, hδ3, h3⟩ := hev_diff
    refine ⟨min (min δ1 δ2) (δ3 / 2), by positivity, ?_, ?_, ?_⟩
    · intro t ht
      refine h1 ?_ ht.1
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_left _ _))
    · intro t ht
      refine h2 ?_ ht.1
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_right _ _))
    · intro t ht
      refine h3 ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have hle : t ≤ δ3 / 2 := le_trans ht.2 (min_le_right _ _)
      linarith
  have hcont : ContinuousOn h (Icc 0 (δ / 2)) :=
    fun t ht => (hδ_diff t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hdiff_on : ∀ t ∈ Ioo 0 (δ / 2), HasDerivAt h (deriv h t) t :=
    fun t ht => (hδ_diff t ⟨ht.1.le, by linarith [ht.2]⟩).hasDerivAt
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope h (deriv h) (by linarith : (0 : ℝ) < δ / 2) hcont hdiff_on
  have hcp : 0 < deriv h c := hδ_pos c ⟨hc.1, by linarith [hc.2]⟩
  have hle : h (δ / 2) ≤ h 0 := hδ_max (δ / 2) ⟨by linarith, by linarith⟩
  have hnonpos : (h (δ / 2) - h 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

private lemma barrier_max_bound {n : ℕ} (hn : 0 < n) {f : Space n → ℝ} {l M : ℝ}
    (hl : 0 < l)
    (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    (hf_nn : ∀ x ∈ ball (0 : Space n) 1, 0 ≤ f x)
    (hlap : ∀ x ∈ ball (0 : Space n) 1, l * f x ≤ lap f x)
    (hM : ∀ y ∈ ball (0 : Space n) (3 / 4), f y ≤ M)
    (hM_nn : 0 ≤ M)
    {x₀ : Space n} (hx₀ : x₀ ∈ ball (0 : Space n) (1 / 2)) :
    f x₀ ≤ 2 * M * Real.exp (-Real.sqrt (l / (2 * n)) / (4 * Real.sqrt n)) := by
  set κ : ℝ := Real.sqrt (l / (2 * n))
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hκ_sq : κ ^ 2 = l / (2 * n) := Real.sq_sqrt (by positivity)
  have hball_sub : closedBall x₀ (1 / 4) ⊆ ball (0 : Space n) (3 / 4) := by
    intro y hy
    rw [mem_ball_zero_iff]
    rw [mem_closedBall] at hy
    rw [mem_ball_zero_iff] at hx₀
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ = dist y x₀ + ‖x₀‖ := by rw [dist_eq_norm]
      _ < 1 / 4 + 1 / 2 := by linarith
      _ = 3 / 4 := by norm_num
  have hball34 : ball (0 : Space n) (3 / 4) ⊆ ball (0 : Space n) 1 :=
    ball_subset_ball (by norm_num)
  have hcomp : IsCompact (closedBall x₀ (1 / 4)) := isCompact_closedBall x₀ (1 / 4)
  have hne : (closedBall x₀ (1 / 4)).Nonempty := nonempty_closedBall.mpr (by norm_num)
  have hw_cont : ContinuousOn (fun x => f x / barrier κ x₀ x) (closedBall x₀ (1 / 4)) := by
    refine ContinuousOn.div ?_ (barrier_continuous κ x₀).continuousOn
      (fun x _ => (barrier_pos κ x₀ x).ne')
    exact hf.continuousOn.mono (hball_sub.trans hball34)
  obtain ⟨y, hy_mem, hy_max⟩ := hcomp.exists_isMaxOn hne hw_cont
  have hx₀_le : f x₀ ≤ f y / barrier κ x₀ y := by
    have h1 : f x₀ / barrier κ x₀ x₀ ≤ f y / barrier κ x₀ y :=
      hy_max (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))
    rwa [barrier_self, div_one] at h1
  -- Case 1: y ∈ ball x₀ (1/4) (interior maximum) => f y = 0
  by_cases hy_int : y ∈ ball x₀ (1 / 4)
  · have hy_in1 : y ∈ ball (0 : Space n) 1 := hball34 (hball_sub (ball_subset_closedBall hy_int))
    have hfy0 : f y = 0 := by
      by_contra hne0
      have hfy_pos : 0 < f y := lt_of_le_of_ne (hf_nn y hy_in1) (Ne.symm hne0)
      have hcoord_le : ∀ i : Fin n, partialD i (partialD i f) y ≤ κ ^ 2 * f y := by
        intro i
        let g1 : ℝ → ℝ := fun t => f (y + t • eVec i)
        let g2 : ℝ → ℝ := fun t => barrier κ x₀ (y + t • eVec i)
        have hopen_line : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • eVec i ∈ ball x₀ (1 / 4) := by
          have hcont_l : Continuous (fun t : ℝ => y + t • eVec i) :=
            continuous_const.add (continuous_id.smul continuous_const)
          exact hcont_l.continuousAt.eventually (isOpen_ball.mem_nhds (by simpa using hy_int))
        have hg1_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g1 t := by
          filter_upwards [hopen_line] with t ht
          exact (hasDerivAt_line isOpen_ball hf i (hball34 (hball_sub (ball_subset_closedBall ht)))).differentiableAt
        have hg1_1 : HasDerivAt g1 (partialD i f y) 0 := by
          have h := hasDerivAt_line isOpen_ball hf i (x := y) (t := 0) (by simpa only [zero_smul, add_zero] using hy_in1)
          simpa only [zero_smul, add_zero] using h
        have hdg1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv g1 t = partialD i f (y + t • eVec i) := by
          filter_upwards [hopen_line] with t ht
          exact (hasDerivAt_line isOpen_ball hf i (hball34 (hball_sub (ball_subset_closedBall ht)))).deriv
        have hg1_2 : HasDerivAt (deriv g1) (partialD i (partialD i f) y) 0 := by
          have h := hasDerivAt_line isOpen_ball (contDiffOn_partialD isOpen_ball hf i) i
            (x := y) (t := 0) (by simpa only [zero_smul, add_zero] using hy_in1)
          have h' : HasDerivAt (fun t : ℝ => partialD i f (y + t • eVec i)) (partialD i (partialD i f) y) 0 := by
            simpa only [zero_smul, add_zero] using h
          exact h'.congr_of_eventuallyEq hdg1_ev
        have hg2_1 : HasDerivAt g2
            ((∏ j ∈ Finset.univ.erase i, Real.cosh (κ * (y.ofLp j - x₀.ofLp j))) *
              (Real.sinh (κ * (y.ofLp i + 0 - x₀.ofLp i)) * κ)) 0 :=
          hasDerivAt_barrier_line κ x₀ y i 0
        have hg2_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g2 t :=
          Eventually.of_forall fun t => (hasDerivAt_barrier_line κ x₀ y i t).differentiableAt
        have hdg2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv g2 t =
            (∏ j ∈ Finset.univ.erase i, Real.cosh (κ * (y.ofLp j - x₀.ofLp j))) *
              (Real.sinh (κ * (y.ofLp i + t - x₀.ofLp i)) * κ) :=
          Eventually.of_forall fun t => (hasDerivAt_barrier_line κ x₀ y i t).deriv
        have hg2_2 : HasDerivAt (deriv g2) (κ ^ 2 * barrier κ x₀ y) 0 := by
          have h := hasDerivAt_barrier_line2 κ x₀ y i 0
          simpa using h.congr_of_eventuallyEq hdg2_ev
        have hmax_l : IsLocalMax (fun t => g1 t / g2 t) 0 := by
          filter_upwards [hopen_line] with t ht
          have := hy_max (ball_subset_closedBall ht)
          simpa [g1, g2] using this
        have hineq := max_quotient_second_deriv hg1_1 hg1_2 hg1_d hg2_1 hg2_2 hg2_d
          (by simpa [g2] using barrier_pos κ x₀ y) hmax_l
        simp only [g1, g2, zero_smul, add_zero] at hineq
        have hbpos := barrier_pos κ x₀ y
        nlinarith
      have hsum : lap f y ≤ (n : ℝ) * (κ ^ 2 * f y) := by
        unfold lap
        calc ∑ i : Fin n, partialD i (partialD i f) y
            ≤ ∑ _i : Fin n, (κ ^ 2 * f y) := Finset.sum_le_sum fun i _ => hcoord_le i
          _ = (n : ℝ) * (κ ^ 2 * f y) := by simp
      have hlap_y := hlap y hy_in1
      have hhalf : (n : ℝ) * (κ ^ 2 * f y) = (l / 2) * f y := by
        rw [hκ_sq]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
      linarith [mul_pos hl hfy_pos]
    have hx₀_le0 : f x₀ ≤ 0 := by rw [hfy0, zero_div] at hx₀_le; exact hx₀_le
    exact hx₀_le0.trans (by positivity)
  -- Case 2: y is on the boundary dist y x₀ = 1/4
  · rw [mem_closedBall] at hy_mem
    rw [mem_ball, not_lt] at hy_int
    have hdist : dist y x₀ = 1 / 4 := le_antisymm hy_mem hy_int
    have hnorm : ‖y - x₀‖ = 1 / 4 := by rwa [dist_eq_norm] at hdist
    -- Find coordinate i with |y_i - x0_i| ≥ (1/4) / √n
    have hex_i : ∃ i : Fin n, 1 / (4 * Real.sqrt n) ≤ |y.ofLp i - x₀.ofLp i| := by
      by_contra hall
      push Not at hall
      have hsum_sq : ∑ i : Fin n, (y.ofLp i - x₀.ofLp i) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        have hlt : ∀ i : Fin n, (y.ofLp i - x₀.ofLp i) ^ 2 < 1 / (16 * (n : ℝ)) := by
          intro i
          have hi := hall i
          have hsq : |y.ofLp i - x₀.ofLp i| ^ 2 < (1 / (4 * Real.sqrt n)) ^ 2 :=
            sq_lt_sq' (by linarith [abs_nonneg (y.ofLp i - x₀.ofLp i)]) hi
          rw [sq_abs] at hsq
          have hrhs : (1 / (4 * Real.sqrt n)) ^ 2 = 1 / (16 * (n : ℝ)) := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
          rwa [hrhs] at hsq
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        calc ∑ i : Fin n, (y.ofLp i - x₀.ofLp i) ^ 2
            < ∑ _i : Fin n, (1 / (16 * (n : ℝ))) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
          _ = (n : ℝ) * (1 / (16 * (n : ℝ))) := by simp
          _ = (1 / 4 : ℝ) ^ 2 := by field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
      have hnsq : ‖y - x₀‖ ^ 2 = ∑ i : Fin n, (y.ofLp i - x₀.ofLp i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]; rfl
      rw [hnorm] at hnsq
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hbar_ge : Real.exp (κ / (4 * Real.sqrt n)) / 2 ≤ barrier κ x₀ y := by
      have h1 : Real.cosh (κ * (y.ofLp i₀ - x₀.ofLp i₀)) ≤ barrier κ x₀ y := by
        unfold barrier
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        have hprod1 : 1 ≤ ∏ j ∈ Finset.univ.erase i₀, Real.cosh (κ * (y.ofLp j - x₀.ofLp j)) :=
          Finset.one_le_prod fun j _ => Real.one_le_cosh _
        exact le_mul_of_one_le_right (Real.cosh_pos _).le hprod1
      have h2 : Real.exp (κ / (4 * Real.sqrt n)) / 2 ≤ Real.cosh (κ * |y.ofLp i₀ - x₀.ofLp i₀|) := by
        rw [Real.cosh_eq]
        have hle : κ / (4 * Real.sqrt n) ≤ κ * |y.ofLp i₀ - x₀.ofLp i₀| := by
          have := mul_le_mul_of_nonneg_left hi₀ hκ_pos.le
          simpa [div_eq_mul_inv] using this
        have hexp : Real.exp (κ / (4 * Real.sqrt n)) ≤ Real.exp (κ * |y.ofLp i₀ - x₀.ofLp i₀|) :=
          Real.exp_le_exp.mpr hle
        have hpos2 : 0 < Real.exp (-(κ * |y.ofLp i₀ - x₀.ofLp i₀|)) := Real.exp_pos _
        linarith
      have h3 : Real.cosh (κ * |y.ofLp i₀ - x₀.ofLp i₀|) = Real.cosh (κ * (y.ofLp i₀ - x₀.ofLp i₀)) := by
        rcases le_total 0 (y.ofLp i₀ - x₀.ofLp i₀) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, mul_neg, Real.cosh_neg]
      linarith
    have hfy_le : f y ≤ M := hM y (hball_sub (mem_closedBall.mpr hy_mem))
    have hdiv_le : f y / barrier κ x₀ y ≤ M / (Real.exp (κ / (4 * Real.sqrt n)) / 2) := by
      have hpos_e : 0 < Real.exp (κ / (4 * Real.sqrt n)) / 2 := by positivity
      calc f y / barrier κ x₀ y
          ≤ M / barrier κ x₀ y := div_le_div_of_nonneg_right hfy_le (barrier_pos κ x₀ y).le
        _ ≤ M / (Real.exp (κ / (4 * Real.sqrt n)) / 2) := div_le_div_of_nonneg_left hM_nn hpos_e hbar_ge
    have heq : M / (Real.exp (κ / (4 * Real.sqrt n)) / 2) =
        2 * M * Real.exp (-κ / (4 * Real.sqrt n)) := by
      rw [neg_div, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne']
    linarith

-- Step 2: Solid-ball mean value inequality for subharmonic C^∞ functions (Δf ≥ 0)
private lemma chord_ibp {a : ℝ} (ha : 0 < a) {g g' g'' : ℝ → ℝ}
    (_hg1 : ∀ t ∈ Icc (-a) a, HasDerivAt g (g' t) t)
    (hg2 : ∀ t ∈ Icc (-a) a, HasDerivAt g' (g'' t) t)
    (hc1 : ContinuousOn g' (Icc (-a) a))
    (hc2 : ContinuousOn g'' (Icc (-a) a)) :
    (∫ t in Ioo (-a) a, (a ^ 2 - t ^ 2) * g'' t) =
      ∫ t in Ioo (-a) a, 2 * t * g' t := by
  have hle : -a ≤ a := by linarith
  have hIoo1 : (∫ t in Ioo (-a) a, (a ^ 2 - t ^ 2) * g'' t) =
      ∫ t in (-a)..a, (a ^ 2 - t ^ 2) * g'' t := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have hIoo2 : (∫ t in Ioo (-a) a, 2 * t * g' t) =
      ∫ t in (-a)..a, 2 * t * g' t := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  rw [hIoo1, hIoo2]
  let F : ℝ → ℝ := fun t => (a ^ 2 - t ^ 2) * g' t
  have hF_deriv : ∀ t ∈ uIcc (-a) a,
      HasDerivAt F ((a ^ 2 - t ^ 2) * g'' t - 2 * t * g' t) t := by
    intro t ht
    rw [uIcc_of_le hle] at ht
    have hpoly : HasDerivAt (fun u : ℝ => a ^ 2 - u ^ 2) (-2 * t) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        have h := (hasDerivAt_id t).pow 2
        have hval : (2 : ℕ) * t ^ (2 - 1) * 1 = 2 * t := by norm_num
        rw [← hval]; exact h
      have hsub := (hasDerivAt_const t (a ^ 2)).sub hsq
      have hval : (0 : ℝ) - 2 * t = -2 * t := by ring
      rw [← hval]; exact hsub
    have hmul := hpoly.mul (hg2 t ht)
    have hval : (-2 * t) * g' t + (a ^ 2 - t ^ 2) * g'' t = (a ^ 2 - t ^ 2) * g'' t - 2 * t * g' t := by ring
    rw [← hval]; exact hmul
  have hint1 : IntervalIntegrable (fun t => (a ^ 2 - t ^ 2) * g'' t) volume (-a) a :=
    (((continuous_const.sub (continuous_id.pow 2)).continuousOn).mul hc2).intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable (fun t => 2 * t * g' t) volume (-a) a :=
    (((continuous_const.mul continuous_id).continuousOn).mul hc1).intervalIntegrable_of_Icc hle
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.sub hint2)
  have hFa : F a = 0 := by simp [F]
  have hFna : F (-a) = 0 := by simp [F]
  rw [hFa, hFna, sub_zero, intervalIntegral.integral_sub hint1 hint2] at hftc
  linarith

private lemma ball_ibp_coord {m : ℕ} (i : Fin (m + 1)) {f : Space (m + 1) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    {y : Space (m + 1)} (hy : y ∈ ball (0 : Space (m + 1)) (3 / 4))
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    r * (∫ u in ball (0 : Space (m + 1)) 1, (1 - ‖u‖ ^ 2) * partialD i (partialD i f) (y + r • u)) =
      2 * (∫ u in ball (0 : Space (m + 1)) 1, u.ofLp i * partialD i f (y + r • u)) := by
  have hy_norm : ‖y‖ < 3 / 4 := mem_ball_zero_iff.mp hy
  have hmap_in : ∀ u ∈ closedBall (0 : Space (m + 1)) 1, y + r • u ∈ ball (0 : Space (m + 1)) 1 := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_ball_zero_iff]
    calc ‖y + r • u‖ ≤ ‖y‖ + ‖r • u‖ := norm_add_le _ _
      _ = ‖y‖ + r * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      _ < 3 / 4 + 1 / 4 * 1 := by nlinarith
      _ = 1 := by norm_num
  -- Volume-preserving equivalence Space (m+1) ≃ᵐ ℝ × (Fin m → ℝ) splitting off coordinate i
  let e1 : Space (m + 1) ≃ᵐ (Fin (m + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  let e : Space (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) := e1.trans e2
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
  let Φ1 : Space (m + 1) → ℝ :=
    Set.indicator (ball (0 : Space (m + 1)) 1) (fun u => (1 - ‖u‖ ^ 2) * partialD i (partialD i f) (y + r • u))
  let Φ2 : Space (m + 1) → ℝ :=
    Set.indicator (ball (0 : Space (m + 1)) 1) (fun u => u.ofLp i * partialD i f (y + r • u))
  have h1_ind : (∫ u in ball (0 : Space (m + 1)) 1, (1 - ‖u‖ ^ 2) * partialD i (partialD i f) (y + r • u)) =
      ∫ u, Φ1 u := (integral_indicator measurableSet_ball).symm
  have h2_ind : (∫ u in ball (0 : Space (m + 1)) 1, u.ofLp i * partialD i f (y + r • u)) =
      ∫ u, Φ2 u := (integral_indicator measurableSet_ball).symm
  rw [h1_ind, h2_ind]
  -- Pull back integrals along e.symm
  have hpull1 : (∫ u, Φ1 u) = ∫ p : ℝ × (Fin m → ℝ), Φ1 (e.symm p) :=
    (he_mp.symm.integral_comp' Φ1).symm
  have hpull2 : (∫ u, Φ2 u) = ∫ p : ℝ × (Fin m → ℝ), Φ2 (e.symm p) :=
    (he_mp.symm.integral_comp' Φ2).symm
  rw [hpull1, hpull2]
  -- Integrability of Φ1 ∘ e.symm and Φ2 ∘ e.symm (bounded compactly supported)
  have hcont_aff : Continuous (fun u : Space (m + 1) => y + r • u) :=
    continuous_const.add (continuous_const_smul r)
  have hcont_d1 : ContinuousOn (fun u => partialD i f (y + r • u)) (closedBall 0 1) :=
    (contDiffOn_partialD isOpen_ball hf i).continuousOn.comp hcont_aff.continuousOn hmap_in
  have hcont_d2 : ContinuousOn (fun u => partialD i (partialD i f) (y + r • u)) (closedBall 0 1) :=
    (contDiffOn_partialD isOpen_ball (contDiffOn_partialD isOpen_ball hf i) i).continuousOn.comp
      hcont_aff.continuousOn hmap_in
  have hint_Φ1 : Integrable Φ1 volume := by
    have hcont : ContinuousOn (fun u => (1 - ‖u‖ ^ 2) * partialD i (partialD i f) (y + r • u)) (closedBall 0 1) :=
      ((continuous_const.sub (continuous_norm.pow 2)).continuousOn).mul hcont_d2
    have hint_on : IntegrableOn (fun u => (1 - ‖u‖ ^ 2) * partialD i (partialD i f) (y + r • u)) (ball 0 1) volume :=
      (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    rwa [← integrable_indicator_iff measurableSet_ball] at hint_on
  have hint_Φ2 : Integrable Φ2 volume := by
    have hcont : ContinuousOn (fun u => u.ofLp i * partialD i f (y + r • u)) (closedBall 0 1) :=
      (EuclideanSpace.proj i).continuous.continuousOn.mul hcont_d1
    have hint_on : IntegrableOn (fun u => u.ofLp i * partialD i f (y + r • u)) (ball 0 1) volume :=
      (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    rwa [← integrable_indicator_iff measurableSet_ball] at hint_on
  have hint1' : Integrable (fun p : ℝ × (Fin m → ℝ) => Φ1 (e.symm p)) (volume.prod volume) :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_Φ1
  have hint2' : Integrable (fun p : ℝ × (Fin m → ℝ) => Φ2 (e.symm p)) (volume.prod volume) :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_Φ2
  -- Fubini: swap to outer v : Fin m → ℝ and inner t : ℝ
  rw [show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_symm _ hint1', MeasureTheory.integral_prod_symm _ hint2',
    ← integral_const_mul, ← integral_const_mul]
  congr 1; ext v
  -- For fixed v : Fin m → ℝ, analyze slice t ↦ e.symm (t, v)
  set S : ℝ := ∑ j : Fin m, (v j) ^ 2
  have hnorm_slice : ∀ t : ℝ, ‖e.symm (t, v)‖ ^ 2 = t ^ 2 + S := by
    intro t
    rw [EuclideanSpace.norm_sq_eq]
    have hsum := Fin.sum_univ_succAbove (fun k : Fin (m + 1) => ‖(e.symm (t, v)).ofLp k‖ ^ 2) i
    rw [hsum]
    congr 1
    · have hi : (e.symm (t, v)).ofLp i = t := by
        simp [e, e1, e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hi, Real.norm_eq_abs, sq_abs]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (e.symm (t, v)).ofLp (i.succAbove j) = v j := by
        simp [e, e1, e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hj, Real.norm_eq_abs, sq_abs]
  have hmem_slice : ∀ t : ℝ, e.symm (t, v) ∈ ball (0 : Space (m + 1)) 1 ↔ t ^ 2 + S < 1 := by
    intro t
    rw [mem_ball_zero_iff]
    constructor
    · intro h
      have h1 : ‖e.symm (t, v)‖ ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (e.symm (t, v))]) h
      rw [hnorm_slice, one_pow] at h1; exact h1
    · intro h
      have h1 : ‖e.symm (t, v)‖ ^ 2 < 1 ^ 2 := by rw [hnorm_slice, one_pow]; exact h
      nlinarith [norm_nonneg (e.symm (t, v))]
  have hcoord_slice : ∀ t : ℝ, (e.symm (t, v)).ofLp i = t := by
    intro t; simp [e, e1, e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
  by_cases hS : 1 ≤ S
  · have hz1 : (fun t : ℝ => Φ1 (e.symm (t, v))) = 0 := by
      ext t; dsimp only [Φ1]
      rw [Set.indicator_of_notMem (by rw [hmem_slice]; nlinarith [sq_nonneg t])]; rfl
    have hz2 : (fun t : ℝ => Φ2 (e.symm (t, v))) = 0 := by
      ext t; dsimp only [Φ2]
      rw [Set.indicator_of_notMem (by rw [hmem_slice]; nlinarith [sq_nonneg t])]; rfl
    rw [hz1, hz2, Pi.zero_def, integral_zero, mul_zero, mul_zero]
  · push Not at hS
    set a : ℝ := Real.sqrt (1 - S)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha_sq : a ^ 2 = 1 - S := Real.sq_sqrt (by linarith)
    have hIoo_iff : ∀ t : ℝ, e.symm (t, v) ∈ ball (0 : Space (m + 1)) 1 ↔ t ∈ Ioo (-a) a := by
      intro t
      rw [hmem_slice, mem_Ioo]
      constructor
      · intro h
        have h1 : t ^ 2 < a ^ 2 := by linarith
        have h2 : |t| < a := by
          rw [← sq_abs] at h1
          nlinarith [abs_nonneg t]
        exact abs_lt.mp h2
      · intro h
        have h2 : |t| < a := abs_lt.mpr h
        have h1 : t ^ 2 < a ^ 2 := by
          rw [← sq_abs]
          exact sq_lt_sq' (by linarith [abs_nonneg t]) h2
        linarith
    have hline_eq : ∀ t : ℝ, y + r • e.symm (t, v) = (y + r • e.symm (0, v)) + (r * t) • eVec i := by
      intro t
      apply PiLp.ext
      intro k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec_apply]
      by_cases hki : k = i
      · subst hki
        simp [hcoord_slice]
      · have hk_eq : (e.symm (t, v)).ofLp k = (e.symm (0, v)).ofLp k := by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp [e, e1, e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp [hki, hk_eq]
    have hcl_in : ∀ t ∈ Icc (-a) a, y + r • e.symm (t, v) ∈ ball (0 : Space (m + 1)) 1 := by
      intro t ht
      refine hmap_in (e.symm (t, v)) ?_
      rw [mem_closedBall_zero_iff]
      have h1 : t ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg t, abs_le.mpr ht]) (abs_le.mpr ht)
      have h2 : ‖e.symm (t, v)‖ ^ 2 ≤ 1 ^ 2 := by rw [hnorm_slice, one_pow]; linarith
      nlinarith [norm_nonneg (e.symm (t, v))]
    let g : ℝ → ℝ := fun t => f (y + r • e.symm (t, v))
    let g' : ℝ → ℝ := fun t => r * partialD i f (y + r • e.symm (t, v))
    let g'' : ℝ → ℝ := fun t => r ^ 2 * partialD i (partialD i f) (y + r • e.symm (t, v))
    have hg1 : ∀ t ∈ Icc (-a) a, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 := hasDerivAt_line isOpen_ball hf i (x := y + r • e.symm (0, v)) (t := r * t)
        (by rw [← hline_eq]; exact hcl_in t ht)
      have hlin : HasDerivAt (fun u : ℝ => r * u) r t := by simpa using (hasDerivAt_id t).const_mul r
      have hcomp := h1.comp t hlin
      have hcomp' : HasDerivAt g (partialD i f (y + r • e.symm (0, v) + (r * t) • eVec i) * r) t :=
        hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u => by
          dsimp only [g, Function.comp_def]; rw [hline_eq u])
      rw [← hline_eq t, mul_comm] at hcomp'
      exact hcomp'
    have hg2 : ∀ t ∈ Icc (-a) a, HasDerivAt g' (g'' t) t := by
      intro t ht
      have h1 := hasDerivAt_line isOpen_ball (contDiffOn_partialD isOpen_ball hf i) i
        (x := y + r • e.symm (0, v)) (t := r * t) (by rw [← hline_eq]; exact hcl_in t ht)
      have hlin : HasDerivAt (fun u : ℝ => r * u) r t := by simpa using (hasDerivAt_id t).const_mul r
      have hcomp := (h1.comp t hlin).const_mul r
      have hcomp' : HasDerivAt g' (r * (partialD i (partialD i f) (y + r • e.symm (0, v) + (r * t) • eVec i) * r)) t :=
        hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u => by
          dsimp only [g', Function.comp_def]; rw [hline_eq u])
      rw [← hline_eq t] at hcomp'
      have hval : r * (partialD i (partialD i f) (y + r • e.symm (t, v)) * r) = g'' t := by
        dsimp only [g'']; ring
      rw [hval] at hcomp'
      exact hcomp'
    have hcont_slice : Continuous (fun t : ℝ => y + r • e.symm (t, v)) := by
      have heq : (fun t : ℝ => y + r • e.symm (t, v)) = fun t => (y + r • e.symm (0, v)) + (r * t) • eVec i :=
        funext hline_eq
      rw [heq]; fun_prop
    have hc1 : ContinuousOn g' (Icc (-a) a) :=
      continuousOn_const.mul ((contDiffOn_partialD isOpen_ball hf i).continuousOn.comp hcont_slice.continuousOn hcl_in)
    have hc2 : ContinuousOn g'' (Icc (-a) a) :=
      continuousOn_const.mul ((contDiffOn_partialD isOpen_ball (contDiffOn_partialD isOpen_ball hf i) i).continuousOn.comp
        hcont_slice.continuousOn hcl_in)
    have hibp := chord_ibp ha_pos hg1 hg2 hc1 hc2
    -- Rewrite LHS and RHS as integrals over Ioo (-a) a
    have hlhs : (∫ t : ℝ, Φ1 (e.symm (t, v))) =
        ∫ t in Ioo (-a) a, (a ^ 2 - t ^ 2) * partialD i (partialD i f) (y + r • e.symm (t, v)) := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      dsimp only [Φ1]
      by_cases ht : t ∈ Ioo (-a) a
      · rw [Set.indicator_of_mem ((hIoo_iff t).mpr ht), Set.indicator_of_mem ht, hnorm_slice]
        congr 1; linarith
      · rw [Set.indicator_of_notMem (mt (hIoo_iff t).mp ht), Set.indicator_of_notMem ht]
    have hrhs : (∫ t : ℝ, Φ2 (e.symm (t, v))) =
        ∫ t in Ioo (-a) a, t * partialD i f (y + r • e.symm (t, v)) := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      dsimp only [Φ2]
      by_cases ht : t ∈ Ioo (-a) a
      · rw [Set.indicator_of_mem ((hIoo_iff t).mpr ht), Set.indicator_of_mem ht, hcoord_slice]
      · rw [Set.indicator_of_notMem (mt (hIoo_iff t).mp ht), Set.indicator_of_notMem ht]
    rw [hlhs, hrhs]
    have h1 : (∫ t in Ioo (-a) a, (a ^ 2 - t ^ 2) * g'' t) =
        r ^ 2 * ∫ t in Ioo (-a) a, (a ^ 2 - t ^ 2) * partialD i (partialD i f) (y + r • e.symm (t, v)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      dsimp only [g'']; ring
    have h2 : (∫ t in Ioo (-a) a, 2 * t * g' t) =
        (2 * r) * ∫ t in Ioo (-a) a, t * partialD i f (y + r • e.symm (t, v)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      dsimp only [g']; ring
    rw [h1, h2] at hibp
    nlinarith

private lemma solid_ball_hasDerivAt {m : ℕ} {f : Space (m + 1) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    {y : Space (m + 1)} (hy : y ∈ ball (0 : Space (m + 1)) (3 / 4))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 4)) :
    HasDerivAt (fun s : ℝ => ∫ u in ball (0 : Space (m + 1)) 1, f (y + s • u))
      (∫ u in ball (0 : Space (m + 1)) 1, ∑ i : Fin (m + 1), u.ofLp i * partialD i f (y + r • u)) r := by
  have hy_norm : ‖y‖ < 3 / 4 := mem_ball_zero_iff.mp hy
  have hmap_in : ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ u ∈ closedBall (0 : Space (m + 1)) 1,
      y + s • u ∈ ball (0 : Space (m + 1)) 1 := by
    intro s hs u hu
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_ball_zero_iff]
    calc ‖y + s • u‖ ≤ ‖y‖ + ‖s • u‖ := norm_add_le _ _
      _ = ‖y‖ + s * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      _ < 3 / 4 + 1 / 4 * 1 := by nlinarith [hs.2, norm_nonneg u, hy_norm]
      _ = 1 := by norm_num
  have hcomp_ru : IsCompact (Icc (0 : ℝ) (1 / 4) ×ˢ closedBall (0 : Space (m + 1)) 1) :=
    isCompact_Icc.prod (isCompact_closedBall 0 1)
  have hcont_f2 : ContinuousOn (fun p : ℝ × Space (m + 1) => f (y + p.1 • p.2))
      (Icc 0 (1 / 4) ×ˢ closedBall 0 1) := by
    refine hf.continuousOn.comp ?_ (fun p hp => hmap_in p.1 hp.1 p.2 hp.2)
    exact (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn
  -- Bound ‖fderiv f (y + s • u) u‖ uniformly on a closed ball around r inside (0, 1/4)
  set η : ℝ := min r (1 / 4 - r) / 2
  have hη : 0 < η := div_pos (lt_min hr.1 (sub_pos.mpr hr.2)) two_pos
  have hsub_Icc : Metric.ball r η ⊆ Icc (0 : ℝ) (1 / 4) := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have h1 : |s - r| < r / 2 := lt_of_lt_of_le hs (by dsimp only [η]; linarith [min_le_left r (1 / 4 - r)])
    have h2 : |s - r| < (1 / 4 - r) / 2 := lt_of_lt_of_le hs (by dsimp only [η]; linarith [min_le_right r (1 / 4 - r)])
    exact ⟨by linarith [(abs_lt.mp h1).1, hr.1], by linarith [(abs_lt.mp h2).2, hr.2]⟩
  have hcont_fd : ContinuousOn (fun p : ℝ × Space (m + 1) =>
      ∑ i : Fin (m + 1), p.2.ofLp i * partialD i f (y + p.1 • p.2))
      (Icc 0 (1 / 4) ×ˢ closedBall 0 1) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn.mul
      ((contDiffOn_partialD isOpen_ball hf i).continuousOn.comp
        (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn
        (fun p hp => hmap_in p.1 hp.1 p.2 hp.2))
  obtain ⟨B, hB⟩ := hcomp_ru.exists_bound_of_continuousOn hcont_fd
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (ball (0 : Space (m + 1)) 1))
    (F := fun s u => f (y + s • u))
    (F' := fun s u => ∑ i : Fin (m + 1), u.ofLp i * partialD i f (y + s • u))
    (bound := fun _ => max B 0)
    (x₀ := r) (Metric.ball_mem_nhds r hη)
  refine (h_res ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds r hη] with s hs
    have hc : ContinuousOn (fun u => f (y + s • u)) (closedBall 0 1) :=
      hcont_f2.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hsub_Icc hs, hu⟩)
    exact (hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  · have hc : ContinuousOn (fun u => f (y + r • u)) (closedBall 0 1) :=
      hcont_f2.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨⟨hr.1.le, hr.2.le⟩, hu⟩)
    exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · have hc : ContinuousOn (fun u => ∑ i : Fin (m + 1), u.ofLp i * partialD i f (y + r • u)) (closedBall 0 1) :=
      hcont_fd.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨⟨hr.1.le, hr.2.le⟩, hu⟩)
    exact (hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu s hs
    exact (hB (s, u) ⟨hsub_Icc hs, ball_subset_closedBall hu⟩).trans (le_max_left _ _)
  · have : Fact (volume (ball (0 : Space (m + 1)) 1) < ⊤) := ⟨measure_ball_lt_top⟩
    exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu s hs
    have hdiff : DifferentiableAt ℝ f (y + s • u) :=
      (hf.contDiffAt (isOpen_ball.mem_nhds (hmap_in s (hsub_Icc hs) u (ball_subset_closedBall hu)))).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => y + t • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add y
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s hline
    have hval : (fderiv ℝ f (y + s • u)) u = ∑ i : Fin (m + 1), u.ofLp i * partialD i f (y + s • u) := by
      have hu_decomp : u = ∑ i : Fin (m + 1), u.ofLp i • eVec i := by
        simpa [eVec] using ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr u).symm
      conv_lhs => arg 2; rw [hu_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    rw [hval] at hcomp
    exact hcomp

private lemma solid_ball_mean_value {m : ℕ} {f : Space (m + 1) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    (hlap_nn : ∀ x ∈ ball (0 : Space (m + 1)) 1, 0 ≤ lap f x)
    {y : Space (m + 1)} (hy : y ∈ ball (0 : Space (m + 1)) (3 / 4)) :
    f y * volume.real (ball (0 : Space (m + 1)) 1) ≤
      ∫ u in ball (0 : Space (m + 1)) 1, f (y + (1 / 4 : ℝ) • u) := by
  let Φ : ℝ → ℝ := fun r => ∫ u in ball (0 : Space (m + 1)) 1, f (y + r • u)
  have hΦ0 : Φ 0 = f y * volume.real (ball (0 : Space (m + 1)) 1) := by
    simp [Φ, smul_eq_mul, mul_comm]
  rw [← hΦ0]
  have hy_norm : ‖y‖ < 3 / 4 := mem_ball_zero_iff.mp hy
  -- Show Φ is continuous on [0, 1/4] and has nonneg derivative on (0, 1/4)
  have hmap_in : ∀ r ∈ Icc (0 : ℝ) (1 / 4), ∀ u ∈ closedBall (0 : Space (m + 1)) 1,
      y + r • u ∈ ball (0 : Space (m + 1)) 1 := by
    intro r hr u hu
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_ball_zero_iff]
    calc ‖y + r • u‖ ≤ ‖y‖ + ‖r • u‖ := norm_add_le _ _
      _ = ‖y‖ + r * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      _ < 3 / 4 + 1 / 4 * 1 := by nlinarith [hr.2, norm_nonneg u, hy_norm]
      _ = 1 := by norm_num
  have hcomp_ru : IsCompact (Icc (0 : ℝ) (1 / 4) ×ˢ closedBall (0 : Space (m + 1)) 1) :=
    isCompact_Icc.prod (isCompact_closedBall 0 1)
  have hcont_f2 : ContinuousOn (fun p : ℝ × Space (m + 1) => f (y + p.1 • p.2))
      (Icc 0 (1 / 4) ×ˢ closedBall 0 1) := by
    refine hf.continuousOn.comp ?_ (fun p hp => hmap_in p.1 hp.1 p.2 hp.2)
    exact (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn
  have hΦ_cont : ContinuousOn Φ (Icc 0 (1 / 4)) := by
    intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have huc := hcomp_ru.uniformContinuousOn_of_continuous hcont_f2
    rw [Metric.uniformContinuousOn_iff] at huc
    set V : ℝ := volume.real (ball (0 : Space (m + 1)) 1) + 1
    have hV : 0 < V := by positivity
    obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / V) (div_pos hε hV)
    refine ⟨δ, hδ, fun r hr hdist => ?_⟩
    rw [Real.dist_eq]
    have hint : ∀ s ∈ Icc (0 : ℝ) (1 / 4), IntegrableOn (fun u => f (y + s • u)) (ball 0 1) volume := by
      intro s hs
      have hc : ContinuousOn (fun u => f (y + s • u)) (closedBall 0 1) :=
        hcont_f2.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hs, hu⟩)
      exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    rw [show Φ r - Φ r₀ = ∫ u in ball (0 : Space (m + 1)) 1, (f (y + r • u) - f (y + r₀ • u)) from
      (integral_sub (hint r hr) (hint r₀ hr₀)).symm]
    have hbd : ‖∫ u in ball (0 : Space (m + 1)) 1, (f (y + r • u) - f (y + r₀ • u))‖ ≤
        (ε / V) * volume.real (ball (0 : Space (m + 1)) 1) := by
      refine norm_setIntegral_le_of_norm_le_const (measure_ball_lt_top) ?_
      intro u hu
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hδ_uc (r, u) ⟨hr, ball_subset_closedBall hu⟩ (r₀, u) ⟨hr₀, ball_subset_closedBall hu⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    rw [Real.norm_eq_abs] at hbd
    have hlt : (ε / V) * volume.real (ball (0 : Space (m + 1)) 1) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hV]
      have hvn : 0 ≤ volume.real (ball (0 : Space (m + 1)) 1) := measureReal_nonneg
      nlinarith
    linarith
  have hΦ_deriv : ∀ r ∈ Ioo (0 : ℝ) (1 / 4),
      HasDerivAt Φ (∫ u in ball (0 : Space (m + 1)) 1, ∑ i : Fin (m + 1), u.ofLp i * partialD i f (y + r • u)) r :=
    fun _ hr => solid_ball_hasDerivAt hf hy hr
  have hΦ_deriv_nn : ∀ r ∈ Ioo (0 : ℝ) (1 / 4),
      0 ≤ ∫ u in ball (0 : Space (m + 1)) 1, ∑ i : Fin (m + 1), u.ofLp i * partialD i f (y + r • u) := by
    intro r hr
    have hint_rhs : ∀ i : Fin (m + 1),
        IntegrableOn (fun u => u.ofLp i * partialD i f (y + r • u)) (ball 0 1) volume := by
      intro i
      have hc : ContinuousOn (fun u => u.ofLp i * partialD i f (y + r • u)) (closedBall 0 1) :=
        (EuclideanSpace.proj i).continuous.continuousOn.mul
          ((contDiffOn_partialD isOpen_ball hf i).continuousOn.comp
            (continuous_const.add (continuous_const_smul r)).continuousOn
            (fun u hu => hmap_in r ⟨hr.1.le, hr.2.le⟩ u hu))
      exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hint_lhs : ∀ i : Fin (m + 1),
        IntegrableOn (fun u => (1 - ‖u‖ ^ 2) * partialD i (partialD i f) (y + r • u)) (ball 0 1) volume := by
      intro i
      have hc : ContinuousOn (fun u => (1 - ‖u‖ ^ 2) * partialD i (partialD i f) (y + r • u)) (closedBall 0 1) :=
        ((continuous_const.sub (continuous_norm.pow 2)).continuousOn).mul
          ((contDiffOn_partialD isOpen_ball (contDiffOn_partialD isOpen_ball hf i) i).continuousOn.comp
            (continuous_const.add (continuous_const_smul r)).continuousOn
            (fun u hu => hmap_in r ⟨hr.1.le, hr.2.le⟩ u hu))
      exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    rw [integral_finsetSum _ (fun i _ => hint_rhs i)]
    have hsum_eq : 2 * (∑ i : Fin (m + 1), ∫ u in ball (0 : Space (m + 1)) 1, u.ofLp i * partialD i f (y + r • u)) =
        r * (∫ u in ball (0 : Space (m + 1)) 1, (1 - ‖u‖ ^ 2) * lap f (y + r • u)) := by
      rw [Finset.mul_sum]
      have h1 : ∑ i : Fin (m + 1), 2 * ∫ u in ball (0 : Space (m + 1)) 1, u.ofLp i * partialD i f (y + r • u) =
          ∑ i : Fin (m + 1), r * ∫ u in ball (0 : Space (m + 1)) 1,
            (1 - ‖u‖ ^ 2) * partialD i (partialD i f) (y + r • u) :=
        Finset.sum_congr rfl fun i _ => (ball_ibp_coord i hf hy hr.1 hr.2.le).symm
      rw [h1, ← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hint_lhs i)]
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun u _ => ?_
      unfold lap; rw [Finset.mul_sum]
    have hlap_int_nn : 0 ≤ ∫ u in ball (0 : Space (m + 1)) 1, (1 - ‖u‖ ^ 2) * lap f (y + r • u) := by
      refine setIntegral_nonneg measurableSet_ball fun u hu => ?_
      have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by
        rw [mem_ball_zero_iff] at hu
        nlinarith [norm_nonneg u]
      exact mul_nonneg h1u (hlap_nn _ (hmap_in r ⟨hr.1.le, hr.2.le⟩ u (ball_subset_closedBall hu)))
    nlinarith [hr.1]
  have hmono : MonotoneOn Φ (Icc 0 (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) hΦ_cont ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => (hΦ_deriv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hΦ_deriv r hr).deriv]
      exact hΦ_deriv_nn r hr
  exact hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)

-- Uniform L2-to-Linf bound on ball 0 (3/4) for subharmonic f ≥ 0
private lemma subharmonic_pointwise_bound {m : ℕ} {f : Space (m + 1) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    (hf_nn : ∀ x ∈ ball (0 : Space (m + 1)) 1, 0 ≤ f x)
    (hL2_int : IntegrableOn (fun x => |f x| ^ 2) (ball 0 1) volume)
    (hL2 : (∫ x in ball (0 : Space (m + 1)) 1, |f x| ^ 2) ≤ 1)
    (hlap_nn : ∀ x ∈ ball (0 : Space (m + 1)) 1, 0 ≤ lap f x)
    {y : Space (m + 1)} (hy : y ∈ ball (0 : Space (m + 1)) (3 / 4)) :
    f y ≤ 4 ^ (m + 1) * (volume.real (ball (0 : Space (m + 1)) 1) + 1) /
      (2 * volume.real (ball (0 : Space (m + 1)) 1)) := by
  have hmv := solid_ball_mean_value hf hlap_nn hy
  have hvol_pos : 0 < volume.real (ball (0 : Space (m + 1)) 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  -- Change of variables u ↦ y + (1/4) • u
  have hchg : (∫ u in ball (0 : Space (m + 1)) 1, f (y + (1 / 4 : ℝ) • u)) =
      (4 : ℝ) ^ (m + 1) * ∫ x in ball y (1 / 4), f x := by
    have hsmul := Measure.integral_comp_smul (μ := volume)
      (f := fun z => Set.indicator (ball (0 : Space (m + 1)) (1 / 4)) (fun w => f (y + w)) z)
      (1 / 4 : ℝ)
    have hcard : Module.finrank ℝ (Space (m + 1)) = m + 1 := by
      simp [Space]
    rw [hcard] at hsmul
    have h1 : (∫ u in ball (0 : Space (m + 1)) 1, f (y + (1 / 4 : ℝ) • u)) =
        ∫ u, Set.indicator (ball (0 : Space (m + 1)) (1 / 4)) (fun w => f (y + w)) ((1 / 4 : ℝ) • u) := by
      rw [← integral_indicator measurableSet_ball]
      congr 1; ext u
      have hiff : (1 / 4 : ℝ) • u ∈ ball (0 : Space (m + 1)) (1 / 4) ↔ u ∈ ball (0 : Space (m + 1)) 1 := by
        rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        constructor <;> intro h <;> linarith
      by_cases hu : u ∈ ball (0 : Space (m + 1)) 1
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu)]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hiff.mp hu)]
    rw [h1, hsmul, smul_eq_mul]
    have hpow : |((1 / 4 : ℝ) ^ (m + 1))⁻¹| = (4 : ℝ) ^ (m + 1) := by
      rw [abs_of_pos (by positivity), one_div, inv_pow, inv_inv]
    rw [hpow]
    congr 1
    rw [integral_indicator measurableSet_ball]
    have htrans := integral_add_left_eq_self (μ := volume) (fun z => Set.indicator (ball y (1 / 4)) f z) y
    have h2 : (∫ w in ball (0 : Space (m + 1)) (1 / 4), f (y + w)) =
        ∫ w, Set.indicator (ball y (1 / 4)) f (y + w) := by
      rw [← integral_indicator measurableSet_ball]
      congr 1; ext w
      have hiff : y + w ∈ ball y (1 / 4) ↔ w ∈ ball (0 : Space (m + 1)) (1 / 4) := by
        rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_zero, add_sub_cancel_left]
      by_cases hw : w ∈ ball (0 : Space (m + 1)) (1 / 4)
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hiff.mpr hw)]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hiff.mp hw)]
    rw [h2, htrans, integral_indicator measurableSet_ball]
  have hball_sub : ball y (1 / 4) ⊆ ball (0 : Space (m + 1)) 1 := by
    intro x hx
    rw [mem_ball_zero_iff] at hy ⊢
    rw [mem_ball, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - y) + y‖ := by abel_nf
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ < 1 / 4 + 3 / 4 := by linarith
      _ = 1 := by norm_num
  have hf_int_on : IntegrableOn f (ball y (1 / 4)) volume := by
    have hcl : closedBall y (1 / 4) ⊆ ball (0 : Space (m + 1)) 1 := by
      intro x hx
      rw [mem_ball_zero_iff] at hy ⊢
      rw [mem_closedBall, dist_eq_norm] at hx
      calc ‖x‖ = ‖(x - y) + y‖ := by abel_nf
        _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        _ < 1 / 4 + 3 / 4 := by linarith
        _ = 1 := by norm_num
    exact ((hf.continuousOn.mono hcl).integrableOn_compact (isCompact_closedBall y (1 / 4))).mono_set
      ball_subset_closedBall
  have hAMGM : (∫ x in ball y (1 / 4), f x) ≤
      (volume.real (ball (0 : Space (m + 1)) 1) + 1) / 2 := by
    have hint_rhs : IntegrableOn (fun x => (1 + |f x| ^ 2) / 2) (ball y (1 / 4)) volume := by
      have : Fact (volume (ball y (1 / 4)) < ⊤) := ⟨measure_ball_lt_top⟩
      exact ((integrable_const (1 : ℝ)).add (hL2_int.mono_set hball_sub)).div_const 2
    have hle1 : (∫ x in ball y (1 / 4), f x) ≤ ∫ x in ball y (1 / 4), (1 + |f x| ^ 2) / 2 := by
      refine setIntegral_mono_on hf_int_on hint_rhs measurableSet_ball fun x hx => ?_
      have hfx : 0 ≤ f x := hf_nn x (hball_sub hx)
      rw [abs_of_nonneg hfx]
      nlinarith [sq_nonneg (f x - 1)]
    have hvol_le : volume.real (ball y (1 / 4)) ≤ volume.real (ball (0 : Space (m + 1)) 1) :=
      measureReal_mono hball_sub measure_ball_lt_top.ne
    have hL2_sub : (∫ x in ball y (1 / 4), |f x| ^ 2) ≤ 1 := by
      calc (∫ x in ball y (1 / 4), |f x| ^ 2)
          ≤ ∫ x in ball (0 : Space (m + 1)) 1, |f x| ^ 2 :=
            setIntegral_mono_set hL2_int (Eventually.of_forall fun _ => sq_nonneg _)
              (Eventually.of_forall fun _ h => hball_sub h)
        _ ≤ 1 := hL2
    have hcalc : (∫ x in ball y (1 / 4), (1 + |f x| ^ 2) / 2) =
        (volume.real (ball y (1 / 4)) + ∫ x in ball y (1 / 4), |f x| ^ 2) / 2 := by
      have : Fact (volume (ball y (1 / 4)) < ⊤) := ⟨measure_ball_lt_top⟩
      rw [integral_div, integral_add (integrable_const (1 : ℝ)) (hL2_int.mono_set hball_sub),
        setIntegral_const, smul_eq_mul, mul_one]
    linarith
  rw [hchg] at hmv
  have hmul : f y * volume.real (ball (0 : Space (m + 1)) 1) ≤
      (4 : ℝ) ^ (m + 1) * ((volume.real (ball (0 : Space (m + 1)) 1) + 1) / 2) :=
    hmv.trans (mul_le_mul_of_nonneg_left hAMGM (by positivity))
  rw [le_div_iff₀ (by positivity)]
  linarith

end OMA.S_mo_297586.Proof

theorem OMA.solution : type_of% @OMA.S_mo_297586.main := by
  intro n f hf hf_nn hL2 hlap
  cases n with
  | zero =>
    have hzero : ∀ l > 0, sSup ((fun x => |f l x|) '' Metric.ball (0 : OMA.S_mo_297586.Space 0) (1 / 2)) = 0 := by
      intro l hl
      have h0 : f l 0 = 0 := by
        have h1 := hlap l hl 0 (Metric.mem_ball_self zero_lt_one)
        have hlap0 : OMA.S_mo_297586.lap (f l) 0 = 0 := by simp [OMA.S_mo_297586.lap]
        rw [hlap0] at h1
        have h2 := hf_nn l hl 0 (Metric.mem_ball_self zero_lt_one)
        nlinarith
      have himg : (fun x => |f l x|) '' Metric.ball (0 : OMA.S_mo_297586.Space 0) (1 / 2) = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, _, rfl⟩
          have hx0 : x = 0 := Subsingleton.elim x 0
          rw [hx0, h0, abs_zero]
        · rintro rfl
          exact ⟨0, Metric.mem_ball_self (by norm_num), by rw [h0, abs_zero]⟩
      rw [himg, csSup_singleton]
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with l hl
    exact (hzero l hl).symm
  | succ m =>
    set V : ℝ := MeasureTheory.volume.real (Metric.ball (0 : OMA.S_mo_297586.Space (m + 1)) 1)
    have hV_pos : 0 < V := by
      dsimp only [V]
      rw [MeasureTheory.Measure.real_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one).ne'
        MeasureTheory.measure_ball_lt_top.ne
    set M : ℝ := (4 : ℝ) ^ (m + 1) * (V + 1) / (2 * V)
    have hM_nn : 0 ≤ M := by positivity
    let bound : ℝ → ℝ := fun l =>
      2 * M * Real.exp (-Real.sqrt (l / (2 * ((m + 1 : ℕ) : ℝ))) / (4 * Real.sqrt ((m + 1 : ℕ) : ℝ)))
    have hbound_lim : Filter.Tendsto bound Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto (fun l : ℝ => -Real.sqrt (l / (2 * ((m + 1 : ℕ) : ℝ))) / (4 * Real.sqrt ((m + 1 : ℕ) : ℝ)))
          Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun l : ℝ => l / (2 * ((m + 1 : ℕ) : ℝ))) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_div_const (by positivity) Filter.tendsto_id
        have h2 : Filter.Tendsto (fun l : ℝ => Real.sqrt (l / (2 * ((m + 1 : ℕ) : ℝ)))) Filter.atTop Filter.atTop :=
          Real.tendsto_sqrt_atTop.comp h1
        have h3 : Filter.Tendsto (fun l : ℝ => Real.sqrt (l / (2 * ((m + 1 : ℕ) : ℝ))) / (4 * Real.sqrt ((m + 1 : ℕ) : ℝ)))
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_div_const (by positivity) h2
        have h4 := Filter.tendsto_neg_atTop_atBot.comp h3
        refine h4.congr fun l => by dsimp only [Function.comp_def]; rw [neg_div]
      have hexp : Filter.Tendsto (fun l : ℝ => Real.exp (-Real.sqrt (l / (2 * ((m + 1 : ℕ) : ℝ))) / (4 * Real.sqrt ((m + 1 : ℕ) : ℝ))))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa [bound] using hexp.const_mul (2 * M)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with l hl
      have hne : ((fun x => |f l x|) '' Metric.ball (0 : OMA.S_mo_297586.Space (m + 1)) (1 / 2)).Nonempty :=
        ⟨|f l 0|, 0, Metric.mem_ball_self (by norm_num), rfl⟩
      have hbdd : BddAbove ((fun x => |f l x|) '' Metric.ball (0 : OMA.S_mo_297586.Space (m + 1)) (1 / 2)) := by
        refine ⟨M, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hx34 : x ∈ Metric.ball (0 : OMA.S_mo_297586.Space (m + 1)) (3 / 4) :=
          Metric.ball_subset_ball (by norm_num) hx
        have hx1 : x ∈ Metric.ball (0 : OMA.S_mo_297586.Space (m + 1)) 1 :=
          Metric.ball_subset_ball (by norm_num) hx
        dsimp only
        rw [abs_of_nonneg (hf_nn l hl x hx1)]
        exact OMA.S_mo_297586.Proof.subharmonic_pointwise_bound (hf l hl) (hf_nn l hl)
          (hL2 l hl).1 (hL2 l hl).2
          (fun z hz => le_trans (mul_nonneg hl.le (hf_nn l hl z hz)) (hlap l hl z hz)) hx34
      exact le_csSup_of_le hbdd ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩ (abs_nonneg _)
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with l hl
      have hne : ((fun x => |f l x|) '' Metric.ball (0 : OMA.S_mo_297586.Space (m + 1)) (1 / 2)).Nonempty :=
        ⟨|f l 0|, 0, Metric.mem_ball_self (by norm_num), rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨x₀, hx₀, rfl⟩
      have hx1 : x₀ ∈ Metric.ball (0 : OMA.S_mo_297586.Space (m + 1)) 1 :=
        Metric.ball_subset_ball (by norm_num) hx₀
      dsimp only
      rw [abs_of_nonneg (hf_nn l hl x₀ hx1)]
      exact OMA.S_mo_297586.Proof.barrier_max_bound (Nat.succ_pos m) hl (hf l hl) (hf_nn l hl)
        (hlap l hl)
        (fun y hy => OMA.S_mo_297586.Proof.subharmonic_pointwise_bound (hf l hl) (hf_nn l hl)
          (hL2 l hl).1 (hL2 l hl).2
          (fun z hz => le_trans (mul_nonneg hl.le (hf_nn l hl z hz)) (hlap l hl z hz)) hy)
        hM_nn hx₀

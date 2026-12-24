import OMAStatements.S_mo_479441
import Mathlib

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff NNReal ENNReal

namespace OMA_mo_479441

noncomputable section

/-! ### Part 1: Calculus of the cutoff weight and dyadic Riemann sums -/

lemma cutoff_zero_r (ρ : ℝ → ℝ) (u : ℝ) :
    OMA.S_mo_479441.cutoff ρ 0 u = ρ 0 := by
  unfold OMA.S_mo_479441.cutoff
  by_cases h : u = 0 <;> simp [h]

lemma integratorWeight_zero_r (ρ : ℝ → ℝ) (t : ℝ) :
    OMA.S_mo_479441.integratorWeight ρ 0 t = 0 := by
  unfold OMA.S_mo_479441.integratorWeight
  have hconst : (fun u : ℝ => OMA.S_mo_479441.cutoff ρ 0 u ^ 2) = fun _ => ρ 0 ^ 2 := by
    ext u; rw [cutoff_zero_r]
  rw [hconst, deriv_const, Real.sqrt_zero, zero_div]

lemma cutoff_eq_zero_near_zero {ρ : ℝ → ℝ} (hρ_supp : HasCompactSupport ρ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ → OMA.S_mo_479441.cutoff ρ r u = 0 := by
  obtain ⟨R, hR⟩ := hρ_supp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨r / (2 * M), by positivity, fun u hu => ?_⟩
  unfold OMA.S_mo_479441.cutoff
  split_ifs with hu0 hr0
  · linarith
  · rfl
  · by_contra hne
    have hmem : r / u ∈ tsupport ρ := subset_tsupport ρ (Function.mem_support.mpr hne)
    have hle : |r / u| ≤ R := by
      have h0 := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h0
      exact h0
    have hu_pos : 0 < |u| := abs_pos.mpr hu0
    have hgt : 2 * M < |r / u| := by
      rw [abs_div, abs_of_pos hr, lt_div_iff₀ hu_pos]
      have h1 : |u| * (2 * M) < r := (lt_div_iff₀ (by positivity)).mp hu
      linarith
    have hRM : R ≤ M := le_max_left R 1
    linarith

lemma contDiff_cutoff_of_pos {ρ : ℝ → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_supp : HasCompactSupport ρ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    obtain ⟨δ, hδ, hzero⟩ := cutoff_eq_zero_near_zero hρ_supp hr
    have hev : (fun t : ℝ => OMA.S_mo_479441.cutoff ρ r t) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hzero t ht
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : (fun t : ℝ => OMA.S_mo_479441.cutoff ρ r t) =ᶠ[𝓝 u] (fun t => ρ (r / t)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_ne hu] with t ht
      unfold OMA.S_mo_479441.cutoff
      simp [ht]
    have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => ρ (r / t)) u :=
      (hρ_smooth.contDiffAt).comp u (contDiffAt_const.div contDiffAt_id hu)
    exact hcd.congr_of_eventuallyEq hev

lemma contDiff_cutoff_sq {ρ : ℝ → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_supp : HasCompactSupport ρ) {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ ∞ (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hconst : (fun u : ℝ => OMA.S_mo_479441.cutoff ρ 0 u ^ 2) = fun _ => ρ 0 ^ 2 := by
      ext u; rw [cutoff_zero_r]
    rw [hconst]
    exact contDiff_const
  · exact (contDiff_cutoff_of_pos hρ_smooth hρ_supp hr_pos).pow 2

lemma monotoneOn_cutoff_sq_of_pos {ρ : ℝ → ℝ} (hρ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x)
    (hρ_anti : AntitoneOn ρ (Ici 0)) {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2) (Ici 0) := by
  intro a ha b hb hab
  dsimp only
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  by_cases ha_eq : a = 0
  · subst ha_eq
    have h0 : OMA.S_mo_479441.cutoff ρ r 0 = 0 := by
      unfold OMA.S_mo_479441.cutoff
      simp [hr.ne']
    rw [h0, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    unfold OMA.S_mo_479441.cutoff
    simp only [ha_pos.ne', hb_pos.ne', ↓reduceIte]
    have hdiv : r / b ≤ r / a := div_le_div_of_nonneg_left hr.le ha_pos hab
    have hρ_le : ρ (r / a) ≤ ρ (r / b) :=
      hρ_anti (div_nonneg hr.le hb_pos.le) (div_nonneg hr.le ha_pos.le) hdiv
    have hnn_a : 0 ≤ ρ (r / a) := hρ_nonneg _ (div_nonneg hr.le ha_pos.le)
    nlinarith

lemma deriv_cutoff_sq_nonneg {ρ : ℝ → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x)
    (hρ_anti : AntitoneOn ρ (Ici 0)) {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ deriv (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2) t := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hconst : (fun u : ℝ => OMA.S_mo_479441.cutoff ρ 0 u ^ 2) = fun _ => ρ 0 ^ 2 := by
      ext u; rw [cutoff_zero_r]
    rw [hconst, deriv_const]
  · have hcd := contDiff_cutoff_sq hρ_smooth hρ_supp hr
    have hdiff : HasDerivAt (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2)
        (deriv (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2) t) t :=
      (hcd.differentiable (by simp) t).hasDerivAt
    have hmono := monotoneOn_cutoff_sq_of_pos hρ_nonneg hρ_anti hr_pos
    have htend : Tendsto (fun h : ℝ => (OMA.S_mo_479441.cutoff ρ r (t + h) ^ 2 -
        OMA.S_mo_479441.cutoff ρ r t ^ 2) / h) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2) t)) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hdiff
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x (hx : 0 < x) => hx.ne'
      have h2 := h1.mono_left (nhdsWithin_mono 0 hsub)
      simpa [smul_eq_mul, div_eq_inv_mul] using h2
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : 0 < h := hh
    have hth : 0 ≤ t + h := by linarith
    exact div_nonneg (sub_nonneg.mpr (hmono ht hth (by linarith))) hh0.le

lemma continuous_integratorWeight {ρ : ℝ → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_supp : HasCompactSupport ρ) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun t : ℝ => OMA.S_mo_479441.integratorWeight ρ r t) := by
  have hcd := contDiff_cutoff_sq hρ_smooth hρ_supp hr
  have hderiv_cont : Continuous (deriv (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2)) :=
    (hcd.continuous_deriv (by simp))
  exact (Real.continuous_sqrt.comp hderiv_cont).div_const _

lemma integratorWeight_sq_eq {ρ : ℝ → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x)
    (hρ_anti : AntitoneOn ρ (Ici 0)) {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    OMA.S_mo_479441.integratorWeight ρ r t ^ 2 =
      deriv (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2) t / (1 + r ^ 2) := by
  unfold OMA.S_mo_479441.integratorWeight
  rw [div_pow, Real.sq_sqrt (deriv_cutoff_sq_nonneg hρ_smooth hρ_supp hρ_nonneg hρ_anti hr ht),
    Real.sq_sqrt (by positivity)]

lemma integral_integratorWeight_sq {ρ : ℝ → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x)
    (hρ_anti : AntitoneOn ρ (Ici 0)) {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, OMA.S_mo_479441.integratorWeight ρ r t ^ 2) =
      if r = 0 then 0 else OMA.S_mo_479441.cutoff ρ r T ^ 2 / (1 + r ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [integratorWeight_zero_r]
  · simp only [hr_pos.ne', ↓reduceIte]
    have hcd := contDiff_cutoff_sq hρ_smooth hρ_supp hr
    have hderiv_cont : Continuous (deriv (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2)) :=
      hcd.continuous_deriv (by simp)
    have hcongr : Set.EqOn (fun t => OMA.S_mo_479441.integratorWeight ρ r t ^ 2)
        (fun t => deriv (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2) t / (1 + r ^ 2))
        (Set.uIcc 0 T) := by
      intro t ht
      rw [Set.uIcc_of_le hT.le] at ht
      exact integratorWeight_sq_eq hρ_smooth hρ_supp hρ_nonneg hρ_anti hr ht.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div]
    have hftc : (∫ t in (0 : ℝ)..T, deriv (fun u : ℝ => OMA.S_mo_479441.cutoff ρ r u ^ 2) t) =
        OMA.S_mo_479441.cutoff ρ r T ^ 2 - OMA.S_mo_479441.cutoff ρ r 0 ^ 2 :=
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hcd.differentiable (by simp) x)
        (hderiv_cont.intervalIntegrable 0 T)
    have h0 : OMA.S_mo_479441.cutoff ρ r 0 = 0 := by
      unfold OMA.S_mo_479441.cutoff; simp [hr_pos.ne']
    rw [hftc, h0, zero_pow two_ne_zero, sub_zero]

/-- Dyadic left-endpoint Riemann sum convergence for any continuous function on [0, T]. -/
lemma tendsto_dyadic_riemann_sum {φ : ℝ → ℝ} (hφ : Continuous φ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => ∑ j : Fin (2 ^ n),
        φ ((j.val : ℝ) * OMA.S_mo_479441.step T n) * OMA.S_mo_479441.step T n)
      atTop (𝓝 (∫ t in (0 : ℝ)..T, φ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn φ (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, huc_bd⟩ := huc (ε / (2 * T)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  refine ⟨N, fun n hn => ?_⟩
  let h : ℝ := OMA.S_mo_479441.step T n
  have hh_pos : 0 < h := by unfold h OMA.S_mo_479441.step; positivity
  have hh_lt : h < δ := by
    unfold h OMA.S_mo_479441.step
    rw [div_lt_iff₀ (by positivity)]
    have h1 : T < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) ≤ (2 ^ n : ℕ) := by
      have : N ≤ 2 ^ n := hn.trans (Nat.le_of_lt Nat.lt_two_pow_self)
      exact_mod_cast this
    nlinarith
  have hgrid_end : ((2 ^ n : ℕ) : ℝ) * h = T := by
    unfold h OMA.S_mo_479441.step
    field_simp
  have hsplit : (∫ t in (0 : ℝ)..T, φ t) =
      ∑ j : Fin (2 ^ n), ∫ t in ((j.val : ℝ) * h)..(((j.val : ℝ) + 1) * h), φ t := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (f := φ) (a := fun k : ℕ => (k : ℝ) * h) (n := 2 ^ n)
      (fun k _ => hφ.intervalIntegrable _ _)
    rw [Nat.cast_zero, zero_mul, hgrid_end] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hterm_eq : ∀ j : Fin (2 ^ n),
      φ ((j.val : ℝ) * h) * h = ∫ _t in ((j.val : ℝ) * h)..(((j.val : ℝ) + 1) * h), φ ((j.val : ℝ) * h) := by
    intro j
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [Real.dist_eq, hsplit]
  have hdiff : (∑ j : Fin (2 ^ n), φ ((j.val : ℝ) * h) * h) -
      (∑ j : Fin (2 ^ n), ∫ t in ((j.val : ℝ) * h)..(((j.val : ℝ) + 1) * h), φ t) =
      ∑ j : Fin (2 ^ n), ∫ t in ((j.val : ℝ) * h)..(((j.val : ℝ) + 1) * h), (φ ((j.val : ℝ) * h) - φ t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm_eq j, ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)]
  rw [hdiff]
  have hle_sum : |∑ j : Fin (2 ^ n), ∫ t in ((j.val : ℝ) * h)..(((j.val : ℝ) + 1) * h),
      (φ ((j.val : ℝ) * h) - φ t)| ≤
      ∑ j : Fin (2 ^ n), (ε / (2 * T)) * h := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hja_le : (j.val : ℝ) * h ≤ ((j.val : ℝ) + 1) * h := by linarith
    have hjb_le : ((j.val : ℝ) + 1) * h ≤ T := by
      have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast j.2
      calc ((j.val : ℝ) + 1) * h = ((j.val + 1 : ℕ) : ℝ) * h := by push_cast; rfl
        _ ≤ ((2 ^ n : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right hj1 hh_pos.le
        _ = T := hgrid_end
    have hbd : ∀ t ∈ Set.Ioc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h),
        ‖φ ((j.val : ℝ) * h) - φ t‖ ≤ ε / (2 * T) := by
      intro t ht
      have h1 : (j.val : ℝ) * h ∈ Set.Icc 0 T := ⟨by positivity, hja_le.trans hjb_le⟩
      have h2 : t ∈ Set.Icc 0 T := ⟨(by positivity : (0 : ℝ) ≤ (j.val : ℝ) * h).trans ht.1.le, ht.2.trans hjb_le⟩
      have hdist : dist ((j.val : ℝ) * h) t < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have := huc_bd _ h1 _ h2 hdist
      rw [Real.dist_eq] at this
      simpa [Real.norm_eq_abs] using this.le
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j.val : ℝ) * h)
      (b := ((j.val : ℝ) + 1) * h) (C := ε / (2 * T)) (f := fun t => φ ((j.val : ℝ) * h) - φ t)
      (fun t ht => by
        rw [Set.uIoc_of_le hja_le] at ht
        exact hbd t ht)
    have hlen : |((j.val : ℝ) + 1) * h - (j.val : ℝ) * h| = h := by
      have : ((j.val : ℝ) + 1) * h - (j.val : ℝ) * h = h := by ring
      rw [this, abs_of_pos hh_pos]
    rw [hlen] at hint_bd
    simpa [Real.norm_eq_abs] using hint_bd
  have hsum_val : (∑ _j : Fin (2 ^ n), (ε / (2 * T)) * h) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_comm ((2 ^ n : ℕ) : ℝ), mul_assoc, hgrid_end]
    field_simp [hT.ne']
  linarith

/-! ### Part 2: Dyadic telescoping and L^2 Gaussian increment bounds -/

lemma step_eq_mul_step (T : ℝ) {n N : ℕ} (h : n ≤ N) :
    OMA.S_mo_479441.step T n = ((2 ^ (N - n) : ℕ) : ℝ) * OMA.S_mo_479441.step T N := by
  unfold OMA.S_mo_479441.step
  have hpow : (2 ^ N : ℕ) = 2 ^ n * 2 ^ (N - n) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [hpow, Nat.cast_mul]
  have h1 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((2 ^ (N - n) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]

lemma increment_telescope {Ω : Type} {m : ℕ} (B : Fin m → ℝ → Ω → ℝ) (T : ℝ)
    {n N : ℕ} (h : n ≤ N) (i : Fin m) (j : Fin (2 ^ n)) (w : Ω) :
    OMA.S_mo_479441.increment B T n (i, j) w =
      ∑ k : Fin (2 ^ (N - n)),
        OMA.S_mo_479441.increment B T N (i, ⟨j.val * 2 ^ (N - n) + k.val, by
          have hpow : 2 ^ n * 2 ^ (N - n) = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le h]
          calc j.val * 2 ^ (N - n) + k.val
              < j.val * 2 ^ (N - n) + 2 ^ (N - n) := Nat.add_lt_add_left k.2 _
            _ = (j.val + 1) * 2 ^ (N - n) := by ring
            _ ≤ 2 ^ n * 2 ^ (N - n) := Nat.mul_le_mul_right _ j.2
            _ = 2 ^ N := hpow⟩) w := by
  let d := N - n
  have hpow : 2 ^ n * 2 ^ d = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le h]
  have hsum : (∑ k : Fin (2 ^ d),
        OMA.S_mo_479441.increment B T N (i, ⟨j.val * 2 ^ d + k.val, by
          calc j.val * 2 ^ d + k.val
              < j.val * 2 ^ d + 2 ^ d := Nat.add_lt_add_left k.2 _
            _ = (j.val + 1) * 2 ^ d := by ring
            _ ≤ 2 ^ n * 2 ^ d := Nat.mul_le_mul_right _ j.2
            _ = 2 ^ N := hpow⟩) w) =
      ∑ k ∈ Finset.range (2 ^ d),
        (B i (((j.val * 2 ^ d + (k + 1) : ℕ) : ℝ) * OMA.S_mo_479441.step T N) w -
         B i (((j.val * 2 ^ d + k : ℕ) : ℝ) * OMA.S_mo_479441.step T N) w) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold OMA.S_mo_479441.increment
    congr 2 <;> push_cast <;> ring
  rw [hsum, Finset.sum_range_sub (fun k => B i (((j.val * 2 ^ d + k : ℕ) : ℝ) * OMA.S_mo_479441.step T N) w)]
  unfold OMA.S_mo_479441.increment
  have hs := step_eq_mul_step T h
  have h1 : (((j.val * 2 ^ d + 2 ^ d : ℕ) : ℝ) * OMA.S_mo_479441.step T N) =
      ((j.val : ℝ) + 1) * OMA.S_mo_479441.step T n := by
    rw [hs]; push_cast; ring
  have h2 : (((j.val * 2 ^ d + 0 : ℕ) : ℝ) * OMA.S_mo_479441.step T N) =
      (j.val : ℝ) * OMA.S_mo_479441.step T n := by
    rw [hs]; push_cast; ring
  rw [h1, h2]

lemma integralSum_refine {Ω : Type} {m : ℕ} (B : Fin m → ℝ → Ω → ℝ)
    (ρ : ℝ → ℝ) (r : Fin m → ℝ) (T : ℝ) {n N : ℕ} (h : n ≤ N) (w : Ω) (i : Fin m) :
    OMA.S_mo_479441.integralSum B ρ r T n w i =
      ∑ j' : Fin (2 ^ N),
        OMA.S_mo_479441.integratorWeight ρ (r i) (((j'.val / 2 ^ (N - n) : ℕ) : ℝ) * OMA.S_mo_479441.step T n) *
          OMA.S_mo_479441.increment B T N (i, j') w := by
  let d := N - n
  have hd_pos : 0 < 2 ^ d := by positivity
  have hpow : 2 ^ n * 2 ^ d = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le h]
  unfold OMA.S_mo_479441.integralSum
  simp_rw [increment_telescope B T h, Finset.mul_sum]
  rw [← Finset.sum_product']
  let e : Fin (2 ^ n) × Fin (2 ^ d) ≃ Fin (2 ^ N) :=
    { toFun := fun jk => ⟨jk.1.val * 2 ^ d + jk.2.val, by
        calc jk.1.val * 2 ^ d + jk.2.val
            < jk.1.val * 2 ^ d + 2 ^ d := Nat.add_lt_add_left jk.2.2 _
          _ = (jk.1.val + 1) * 2 ^ d := by ring
          _ ≤ 2 ^ n * 2 ^ d := Nat.mul_le_mul_right _ jk.1.2
          _ = 2 ^ N := hpow⟩
      invFun := fun j' =>
        (⟨j'.val / 2 ^ d, (Nat.div_lt_iff_lt_mul hd_pos).mpr (hpow.symm ▸ j'.2)⟩,
         ⟨j'.val % 2 ^ d, Nat.mod_lt _ hd_pos⟩)
      left_inv := fun ⟨j, k⟩ => by
        ext
        · dsimp only
          rw [mul_comm j.val (2 ^ d), Nat.mul_add_div hd_pos, Nat.div_eq_of_lt k.2, add_zero]
        · dsimp only
          rw [mul_comm j.val (2 ^ d), Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
      right_inv := fun j' => by
        ext
        dsimp only
        rw [mul_comm, Nat.div_add_mod] }
  refine Fintype.sum_equiv e _ _ fun ⟨j, k⟩ => ?_
  have hdiv : (e (j, k)).val / 2 ^ d = j.val := by
    dsimp [e]
    rw [mul_comm j.val (2 ^ d), Nat.mul_add_div hd_pos, Nat.div_eq_of_lt k.2, add_zero]
  rw [hdiv]
  rfl

lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := v)
  have hmem := memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)
  rw [variance_eq_integral hmem.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

lemma integral_lincomb_sq_indep_gaussian {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} (hX_ind : iIndepFun X μ)
    {v : ℝ≥0} (hX_m : ∀ k, Measurable (X k))
    (hX_law : ∀ k, Measure.map (X k) μ = gaussianReal 0 v)
    (a : ι → ℝ) :
    (∫ w, (∑ k : ι, a k * X k w) ^ 2 ∂μ) = ∑ k : ι, a k ^ 2 * (v : ℝ) := by
  have hX_mem2 : ∀ k, MemLp (X k) 2 μ := fun k => by
    have hmem := memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)
    rw [← hX_law k] at hmem
    exact (memLp_map_measure_iff hmem.aestronglyMeasurable (hX_m k).aemeasurable).mp hmem
  have hX_mean : ∀ k, ∫ w, X k w ∂μ = 0 := fun k => by
    have := integral_id_gaussianReal (μ := 0) (v := v)
    rw [← hX_law k, integral_map (f := fun x : ℝ => x) (hX_m k).aemeasurable continuous_id.aestronglyMeasurable] at this
    exact this
  have hX_sq : ∀ k, ∫ w, (X k w) ^ 2 ∂μ = (v : ℝ) := fun k => by
    have := integral_sq_gaussianReal_zero v
    rw [← hX_law k, integral_map (hX_m k).aemeasurable (continuous_pow 2).aestronglyMeasurable] at this
    exact this
  have hprod_int : ∀ k l : ι, Integrable (fun w => (a k * X k w) * (a l * X l w)) μ := fun k l =>
    ((hX_mem2 k).const_mul (a k)).integrable_mul ((hX_mem2 l).const_mul (a l))
  have hexpand : (fun w => (∑ k : ι, a k * X k w) ^ 2) =
      fun w => ∑ k : ι, ∑ l : ι, (a k * X k w) * (a l * X l w) := by
    ext w; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
  rw [hexpand, integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hprod_int k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finset_sum _ fun l _ => hprod_int k l, Finset.sum_eq_single k]
  · have hEq : (fun w => (a k * X k w) * (a k * X k w)) = fun w => a k ^ 2 * (X k w) ^ 2 := by
      ext w; ring
    rw [hEq, integral_const_mul, hX_sq k]
  · intro l _ hlk
    have hEq : (fun w => (a k * X k w) * (a l * X l w)) = fun w => (a k * a l) * (X k w * X l w) := by
      ext w; ring
    rw [hEq, integral_const_mul]
    have hind_kl : IndepFun (X k) (X l) μ := hX_ind.indepFun hlk.symm
    change a k * a l * ∫ w, (X k * X l) w ∂μ = 0
    rw [hind_kl.integral_mul_eq_mul_integral (hX_m k).aestronglyMeasurable (hX_m l).aestronglyMeasurable,
      hX_mean k, zero_mul, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma integralSum_memLp2 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (B : Fin m → ℝ → Ω → ℝ) (ρ : ℝ → ℝ) (r : Fin m → ℝ) (T : ℝ)
    (hB : ∀ n : ℕ, iIndepFun (OMA.S_mo_479441.increment B T n) μ ∧
      ∀ ij, Measurable (OMA.S_mo_479441.increment B T n ij) ∧
        Measure.map (OMA.S_mo_479441.increment B T n ij) μ =
          gaussianReal 0 ((OMA.S_mo_479441.step T n).toNNReal))
    (n : ℕ) :
    MemLp (OMA.S_mo_479441.integralSum B ρ r T n) 2 μ := by
  have hcoord : ∀ i : Fin m, MemLp (fun w => OMA.S_mo_479441.integralSum B ρ r T n w i) 2 μ := by
    intro i
    unfold OMA.S_mo_479441.integralSum
    refine memLp_finset_sum _ fun j _ => ?_
    have hmem_inc : MemLp (OMA.S_mo_479441.increment B T n (i, j)) 2 μ := by
      have hmem := memLp_id_gaussianReal' (μ := 0) (v := (OMA.S_mo_479441.step T n).toNNReal) 2 (by norm_num)
      rw [← ((hB n).2 (i, j)).2] at hmem
      exact (memLp_map_measure_iff hmem.aestronglyMeasurable ((hB n).2 (i, j)).1.aemeasurable).mp hmem
    exact hmem_inc.const_mul _
  have hmeas : AEStronglyMeasurable (OMA.S_mo_479441.integralSum B ρ r T n) μ := by
    refine Measurable.aestronglyMeasurable ?_
    rw [measurable_pi_iff]
    intro i
    unfold OMA.S_mo_479441.integralSum
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((hB n).2 (i, j)).1
  have hnorm_le : ∀ w, ‖OMA.S_mo_479441.integralSum B ρ r T n w‖ₑ ^ (2 : ℝ) ≤
      ∑ i : Fin m, ‖OMA.S_mo_479441.integralSum B ρ r T n w i‖ₑ ^ (2 : ℝ) := by
    intro w
    by_cases hm0 : m = 0
    · subst hm0
      have : OMA.S_mo_479441.integralSum B ρ r T n w = 0 := Subsingleton.elim _ _
      simp [this]
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin m => ‖OMA.S_mo_479441.integralSum B ρ r T n w i‖) Finset.univ_nonempty
      have hsup_le : ‖OMA.S_mo_479441.integralSum B ρ r T n w‖ₑ ≤
          ‖OMA.S_mo_479441.integralSum B ρ r T n w i₀‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
          fun i => hi₀ i (Finset.mem_univ i))
      exact (ENNReal.rpow_le_rpow hsup_le zero_le_two).trans
        (Finset.single_le_sum (f := fun i : Fin m => ‖OMA.S_mo_479441.integralSum B ρ r T n w i‖ₑ ^ (2 : ℝ))
          (fun _ _ => bot_le) (Finset.mem_univ i₀))
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  calc (∫⁻ w, ‖OMA.S_mo_479441.integralSum B ρ r T n w‖ₑ ^ (2 : ℝ) ∂μ)
      ≤ ∫⁻ w, ∑ i : Fin m, ‖OMA.S_mo_479441.integralSum B ρ r T n w i‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_mono hnorm_le
    _ = ∑ i : Fin m, ∫⁻ w, ‖OMA.S_mo_479441.integralSum B ρ r T n w i‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_finset_sum' _ fun i _ => (hcoord i).aestronglyMeasurable.enorm.pow_const 2
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.mpr fun i _ => ?_
        have hlt := (hcoord i).2
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlt
        simp only [ENNReal.toReal_ofNat] at hlt
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
        exact lt_irrefl ⊤ hlt

lemma integralSum_cauchy_L2 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (B : Fin m → ℝ → Ω → ℝ) {ρ : ℝ → ℝ} {r : Fin m → ℝ} {T : ℝ}
    (hT : 0 < T) (hr : ∀ i, 0 ≤ r i)
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_supp : HasCompactSupport ρ)
    (hB : ∀ n : ℕ, iIndepFun (OMA.S_mo_479441.increment B T n) μ ∧
      ∀ ij, Measurable (OMA.S_mo_479441.increment B T n ij) ∧
        Measure.map (OMA.S_mo_479441.increment B T n ij) μ =
          gaussianReal 0 ((OMA.S_mo_479441.step T n).toNNReal)) :
    CauchySeq (fun n : ℕ => (integralSum_memLp2 B ρ r T hB n).toLp (OMA.S_mo_479441.integralSum B ρ r T n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hδ_ex : ∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 T, |x - y| < δ →
        |OMA.S_mo_479441.integratorWeight ρ (r i) x - OMA.S_mo_479441.integratorWeight ρ (r i) y| <
          ε / (2 * Real.sqrt ((m + 1 : ℕ) * T)) := by
    intro i
    have huc : UniformContinuousOn (OMA.S_mo_479441.integratorWeight ρ (r i)) (Set.Icc 0 T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (continuous_integratorWeight hρ_smooth hρ_supp (hr i)).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hbd⟩ := huc (ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) (by positivity)
    exact ⟨δ, hδ, fun x hx y hy hxy => by simpa [Real.dist_eq] using hbd x hx y hy (by simpa [Real.dist_eq] using hxy)⟩
  choose δ hδ_pos hδ_bd using hδ_ex
  let δ₀ : ℝ := if hm : m = 0 then 1 else Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩) δ
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    split_ifs with hm
    · exact zero_lt_one
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩) δ
      rw [hi₀]; exact hδ_pos i₀
  have hδ₀_le : ∀ i : Fin m, δ₀ ≤ δ i := by
    intro i
    dsimp [δ₀]
    split_ifs with hm
    · exact Fin.elim0 (hm ▸ i)
    · exact Finset.inf'_le δ (Finset.mem_univ i)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ₀)
  have hle_half : ∀ n N : ℕ, N₀ ≤ n → n ≤ N →
      dist ((integralSum_memLp2 B ρ r T hB n).toLp (OMA.S_mo_479441.integralSum B ρ r T n))
           ((integralSum_memLp2 B ρ r T hB N).toLp (OMA.S_mo_479441.integralSum B ρ r T N)) < ε / 2 := by
    intro n N hn hnN
    have hstep_lt : OMA.S_mo_479441.step T n < δ₀ := by
      unfold OMA.S_mo_479441.step
      rw [div_lt_iff₀ (by positivity)]
      have h1 : T < (N₀ : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (2 ^ n : ℕ) := by
        have : N₀ ≤ 2 ^ n := hn.trans (Nat.le_of_lt Nat.lt_two_pow_self)
        exact_mod_cast this
      nlinarith
    have hed : edist ((integralSum_memLp2 B ρ r T hB n).toLp (OMA.S_mo_479441.integralSum B ρ r T n))
        ((integralSum_memLp2 B ρ r T hB N).toLp (OMA.S_mo_479441.integralSum B ρ r T N)) =
        eLpNorm (OMA.S_mo_479441.integralSum B ρ r T n - OMA.S_mo_479441.integralSum B ρ r T N) 2 μ := by
      rw [Lp.edist_toLp_toLp]
    rw [Lp.dist_edist, hed]
    let c : Fin m → Fin (2 ^ N) → ℝ := fun i j' =>
      OMA.S_mo_479441.integratorWeight ρ (r i) (((j'.val / 2 ^ (N - n) : ℕ) : ℝ) * OMA.S_mo_479441.step T n) -
      OMA.S_mo_479441.integratorWeight ρ (r i) ((j'.val : ℝ) * OMA.S_mo_479441.step T N)
    have hc_bd : ∀ i j', |c i j'| < ε / (2 * Real.sqrt ((m + 1 : ℕ) * T)) := by
      intro i j'
      let x := ((j'.val / 2 ^ (N - n) : ℕ) : ℝ) * OMA.S_mo_479441.step T n
      let y := (j'.val : ℝ) * OMA.S_mo_479441.step T N
      have hd_pos : 0 < 2 ^ (N - n) := by positivity
      have hpow : 2 ^ n * 2 ^ (N - n) = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le hnN]
      have hx_mem : x ∈ Set.Icc 0 T := by
        constructor
        · dsimp [x, OMA.S_mo_479441.step]; positivity
        · have hq : j'.val / 2 ^ (N - n) < 2 ^ n :=
            (Nat.div_lt_iff_lt_mul hd_pos).mpr (hpow.symm ▸ j'.2)
          have hq_le : ((j'.val / 2 ^ (N - n) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hq.le
          calc x ≤ ((2 ^ n : ℕ) : ℝ) * OMA.S_mo_479441.step T n :=
                mul_le_mul_of_nonneg_right hq_le (by unfold OMA.S_mo_479441.step; positivity)
            _ = T := by unfold OMA.S_mo_479441.step; field_simp
      have hy_mem : y ∈ Set.Icc 0 T := by
        constructor
        · dsimp [y, OMA.S_mo_479441.step]; positivity
        · have hj_le : (j'.val : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast j'.2.le
          calc y ≤ ((2 ^ N : ℕ) : ℝ) * OMA.S_mo_479441.step T N :=
                mul_le_mul_of_nonneg_right hj_le (by unfold OMA.S_mo_479441.step; positivity)
            _ = T := by unfold OMA.S_mo_479441.step; field_simp
      have hxy : |x - y| < δ i := by
        have hstepN := step_eq_mul_step T hnN
        have hdiv_mod_nat : j'.val = (j'.val / 2 ^ (N - n)) * 2 ^ (N - n) + j'.val % 2 ^ (N - n) := by
          rw [mul_comm, Nat.div_add_mod]
        have hdiv_mod : (j'.val : ℝ) = ((j'.val / 2 ^ (N - n) : ℕ) : ℝ) * ((2 ^ (N - n) : ℕ) : ℝ) +
            ((j'.val % 2 ^ (N - n) : ℕ) : ℝ) := by
          exact_mod_cast hdiv_mod_nat
        have hdiff_yx : y - x = ((j'.val % 2 ^ (N - n) : ℕ) : ℝ) * OMA.S_mo_479441.step T N := by
          dsimp [x, y]
          rw [hstepN, hdiv_mod]
          ring
        have hrem_lt : ((j'.val % 2 ^ (N - n) : ℕ) : ℝ) < ((2 ^ (N - n) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mod_lt j'.val hd_pos
        have hnn : 0 ≤ y - x := by rw [hdiff_yx]; unfold OMA.S_mo_479441.step; positivity
        have hlt_step : y - x < OMA.S_mo_479441.step T n := by
          rw [hdiff_yx, hstepN]
          exact mul_lt_mul_of_pos_right hrem_lt (by unfold OMA.S_mo_479441.step; positivity)
        rw [abs_sub_comm, abs_of_nonneg hnn]
        exact hlt_step.trans (hstep_lt.trans_le (hδ₀_le i))
      exact hδ_bd i x hx_mem y hy_mem hxy
    have hcoord_L2 : ∀ i : Fin m,
        (∫ w, (OMA.S_mo_479441.integralSum B ρ r T n w i - OMA.S_mo_479441.integralSum B ρ r T N w i) ^ 2 ∂μ) ≤
          (ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * T := by
      intro i
      have hsub : ∀ w, OMA.S_mo_479441.integralSum B ρ r T n w i - OMA.S_mo_479441.integralSum B ρ r T N w i =
          ∑ j' : Fin (2 ^ N), c i j' * OMA.S_mo_479441.increment B T N (i, j') w := by
        intro w
        rw [integralSum_refine B ρ r T hnN w i]
        unfold OMA.S_mo_479441.integralSum
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j' _ => ?_
        dsimp [c]; ring
      simp_rw [hsub]
      have hind_i : iIndepFun (fun j' : Fin (2 ^ N) => OMA.S_mo_479441.increment B T N (i, j')) μ :=
        (hB N).1.precomp (fun j₁ j₂ h => by simpa using h)
      rw [integral_lincomb_sq_indep_gaussian hind_i (fun j' => ((hB N).2 (i, j')).1)
        (fun j' => ((hB N).2 (i, j')).2)]
      have hv : ((OMA.S_mo_479441.step T N).toNNReal : ℝ) = OMA.S_mo_479441.step T N :=
        Real.coe_toNNReal _ (by unfold OMA.S_mo_479441.step; positivity)
      rw [hv]
      calc (∑ j' : Fin (2 ^ N), c i j' ^ 2 * OMA.S_mo_479441.step T N)
          ≤ ∑ _j' : Fin (2 ^ N), (ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * OMA.S_mo_479441.step T N := by
            refine Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_right ?_ (by unfold OMA.S_mo_479441.step; positivity)
            have h1 := (hc_bd i j').le
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, mul_comm ((2 ^ N : ℕ) : ℝ), mul_assoc]
            congr 1
            unfold OMA.S_mo_479441.step; field_simp
    have hmem_sub : MemLp (OMA.S_mo_479441.integralSum B ρ r T n - OMA.S_mo_479441.integralSum B ρ r T N) 2 μ :=
      (integralSum_memLp2 B ρ r T hB n).sub (integralSum_memLp2 B ρ r T hB N)
    have hlint_le : (∫⁻ w, ‖(OMA.S_mo_479441.integralSum B ρ r T n - OMA.S_mo_479441.integralSum B ρ r T N) w‖ₑ ^ (2 : ℝ) ∂μ) ≤
        ENNReal.ofReal ((m : ℝ) * ((ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * T)) := by
      have hpt : ∀ w, ‖(OMA.S_mo_479441.integralSum B ρ r T n - OMA.S_mo_479441.integralSum B ρ r T N) w‖ₑ ^ (2 : ℝ) ≤
          ∑ i : Fin m, ENNReal.ofReal ((OMA.S_mo_479441.integralSum B ρ r T n w i -
            OMA.S_mo_479441.integralSum B ρ r T N w i) ^ 2) := by
        intro w
        by_cases hm0 : m = 0
        · subst hm0
          have : (OMA.S_mo_479441.integralSum B ρ r T n - OMA.S_mo_479441.integralSum B ρ r T N) w = 0 :=
            Subsingleton.elim _ _
          simp [this]
        · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
            (fun i : Fin m => ‖OMA.S_mo_479441.integralSum B ρ r T n w i -
              OMA.S_mo_479441.integralSum B ρ r T N w i‖) Finset.univ_nonempty
          have hle1 : ‖(OMA.S_mo_479441.integralSum B ρ r T n - OMA.S_mo_479441.integralSum B ρ r T N) w‖ₑ ≤
              ‖OMA.S_mo_479441.integralSum B ρ r T n w i₀ - OMA.S_mo_479441.integralSum B ρ r T N w i₀‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
              fun i => hi₀ i (Finset.mem_univ i))
          have hpow_eq : ‖OMA.S_mo_479441.integralSum B ρ r T n w i₀ -
              OMA.S_mo_479441.integralSum B ρ r T N w i₀‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal ((OMA.S_mo_479441.integralSum B ρ r T n w i₀ -
                OMA.S_mo_479441.integralSum B ρ r T N w i₀) ^ 2) := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              Real.rpow_two, Real.norm_eq_abs, sq_abs]
          exact ((ENNReal.rpow_le_rpow hle1 zero_le_two).trans_eq hpow_eq).trans
            (Finset.single_le_sum (f := fun i : Fin m =>
              ENNReal.ofReal ((OMA.S_mo_479441.integralSum B ρ r T n w i -
                OMA.S_mo_479441.integralSum B ρ r T N w i) ^ 2))
              (fun _ _ => bot_le) (Finset.mem_univ i₀))
      calc (∫⁻ w, ‖(OMA.S_mo_479441.integralSum B ρ r T n - OMA.S_mo_479441.integralSum B ρ r T N) w‖ₑ ^ (2 : ℝ) ∂μ)
          ≤ ∫⁻ w, ∑ i : Fin m, ENNReal.ofReal ((OMA.S_mo_479441.integralSum B ρ r T n w i -
              OMA.S_mo_479441.integralSum B ρ r T N w i) ^ 2) ∂μ := lintegral_mono hpt
        _ = ∑ i : Fin m, ∫⁻ w, ENNReal.ofReal ((OMA.S_mo_479441.integralSum B ρ r T n w i -
              OMA.S_mo_479441.integralSum B ρ r T N w i) ^ 2) ∂μ := by
            refine lintegral_finset_sum _ fun i _ => ?_
            exact ENNReal.measurable_ofReal.comp
              (((Finset.measurable_sum _ fun j _ => measurable_const.mul ((hB n).2 (i, j)).1).sub
                (Finset.measurable_sum _ fun j _ => measurable_const.mul ((hB N).2 (i, j)).1)).pow_const 2)
        _ = ∑ i : Fin m, ENNReal.ofReal (∫ w, (OMA.S_mo_479441.integralSum B ρ r T n w i -
              OMA.S_mo_479441.integralSum B ρ r T N w i) ^ 2 ∂μ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hint_i : Integrable (fun w => (OMA.S_mo_479441.integralSum B ρ r T n w i -
                OMA.S_mo_479441.integralSum B ρ r T N w i) ^ 2) μ := by
              have hci : MemLp (fun w => OMA.S_mo_479441.integralSum B ρ r T n w i -
                  OMA.S_mo_479441.integralSum B ρ r T N w i) 2 μ :=
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp_memLp' hmem_sub
              exact (hci.integrable_mul hci).congr (ae_of_all _ fun w => by simp [sq])
            exact (ofReal_integral_eq_lintegral_ofReal hint_i (ae_of_all _ fun _ => sq_nonneg _)).symm
        _ ≤ ∑ _i : Fin m, ENNReal.ofReal ((ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * T) :=
            Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (hcoord_L2 i)
        _ = ENNReal.ofReal ((m : ℝ) * ((ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * T)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    have hval_lt : (m : ℝ) * ((ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * T) < (ε / 2) ^ 2 := by
      have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) * T := by positivity
      have hsq : (ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * T =
          (ε / 2) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hden_pos.le]
        have hTne : T ≠ 0 := hT.ne'
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hTne, hm1]
      rw [hsq, ← mul_div_assoc]
      rw [div_lt_iff₀ (by positivity)]
      have hm_lt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [mul_comm ((ε / 2) ^ 2)]
      exact mul_lt_mul_of_pos_right hm_lt (by positivity)
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hstrict : (∫⁻ w, ‖(OMA.S_mo_479441.integralSum B ρ r T n - OMA.S_mo_479441.integralSum B ρ r T N) w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) <
        ENNReal.ofReal (ε / 2) := by
      calc _ ≤ (ENNReal.ofReal ((m : ℝ) * ((ε / (2 * Real.sqrt ((m + 1 : ℕ) * T))) ^ 2 * T))) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow hlint_le (by positivity)
        _ < (ENNReal.ofReal ((ε / 2) ^ 2)) ^ (1 / (2 : ℝ)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity)]
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
              (Real.rpow_lt_rpow (by positivity) hval_lt (by positivity))
        _ = ENNReal.ofReal (ε / 2) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), ← Real.rpow_two,
              ← Real.rpow_mul (by positivity), mul_one_div_cancel two_ne_zero, Real.rpow_one]
    have hto := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hstrict
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  refine ⟨N₀, fun n hn k hk => ?_⟩
  rcases le_total n k with hnk | hkn
  · exact (hle_half n k hn hnk).trans (by linarith)
  · rw [dist_comm]
    exact (hle_half k n hk hkn).trans (by linarith)

/-! ### Part 3: Characteristic function calculation and identification of the limit law -/

lemma norm_cexp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hdiff : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
    exact h1.cexp
  have hnorm : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I) * Complex.I‖ ≤ 1 := fun x => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
    (f' := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
    (s := Set.univ) (C := 1) (fun x _ => (hdiff x).hasDerivWithinAt) (fun x _ => hnorm x)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hlip

lemma charFunDual_gaussianReal_comp (v : ℝ≥0) (M : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 v) M = Complex.exp (-(v : ℂ) * ((M 1 : ℝ) : ℂ) ^ 2 / 2) := by
  have hM : ∀ x : ℝ, M x = M 1 * x := fun x => by
    calc M x = M (x • (1 : ℝ)) := by simp
      _ = x * M 1 := by rw [map_smul, smul_eq_mul]
      _ = M 1 * x := mul_comm _ _
  have hcf : charFunDual (gaussianReal 0 v) M = charFun (gaussianReal 0 v) (M 1) := by
    rw [charFunDual_apply, charFun_apply]
    congr 1; ext x
    simp [hM x, mul_comm]
  rw [hcf, charFun_gaussianReal]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  ring

lemma charFunDual_pi_gaussianReal {m : ℕ} (v : Fin m → ℝ≥0) (L : StrongDual ℝ (Fin m → ℝ)) :
    charFunDual (Measure.pi (fun i : Fin m => gaussianReal 0 (v i))) L =
      Complex.exp (-(∑ i : Fin m, ((v i : ℝ) : ℂ) * ((L (Pi.single i 1) : ℝ) : ℂ) ^ 2) / 2) := by
  rw [charFunDual_pi]
  have hterm : ∀ i : Fin m,
      charFunDual (gaussianReal 0 (v i)) (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i)) =
        Complex.exp (-((v i : ℝ) : ℂ) * ((L (Pi.single i 1) : ℝ) : ℂ) ^ 2 / 2) := fun i => by
    rw [charFunDual_gaussianReal_comp]
    rfl
  simp_rw [hterm, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma charFunDual_integralSum {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (B : Fin m → ℝ → Ω → ℝ) (ρ : ℝ → ℝ) (r : Fin m → ℝ) (T : ℝ) (hT : 0 < T)
    (hB : ∀ n : ℕ, iIndepFun (OMA.S_mo_479441.increment B T n) μ ∧
      ∀ ij, Measurable (OMA.S_mo_479441.increment B T n ij) ∧
        Measure.map (OMA.S_mo_479441.increment B T n ij) μ =
          gaussianReal 0 ((OMA.S_mo_479441.step T n).toNNReal))
    (n : ℕ) (L : StrongDual ℝ (Fin m → ℝ)) :
    charFunDual (Measure.map (OMA.S_mo_479441.integralSum B ρ r T n) μ) L =
      Complex.exp (-(∑ i : Fin m,
        ((∑ j : Fin (2 ^ n), OMA.S_mo_479441.integratorWeight ρ (r i) ((j.val : ℝ) * OMA.S_mo_479441.step T n) ^ 2 *
          OMA.S_mo_479441.step T n : ℝ) : ℂ) * ((L (Pi.single i 1) : ℝ) : ℂ) ^ 2) / 2) := by
  have hS_meas : Measurable (OMA.S_mo_479441.integralSum B ρ r T n) := by
    rw [measurable_pi_iff]
    intro i
    unfold OMA.S_mo_479441.integralSum
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((hB n).2 (i, j)).1
  have hcf_asm : AEStronglyMeasurable (fun v : Fin m → ℝ => Complex.exp ((L v : ℂ) * Complex.I))
      (Measure.map (OMA.S_mo_479441.integralSum B ρ r T n) μ) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
  rw [charFunDual_apply, integral_map hS_meas.aemeasurable hcf_asm]
  let c : Fin m × Fin (2 ^ n) → ℝ := fun ij =>
    L (Pi.single ij.1 1) * OMA.S_mo_479441.integratorWeight ρ (r ij.1) ((ij.2.val : ℝ) * OMA.S_mo_479441.step T n)
  have hL_expand : ∀ w, L (OMA.S_mo_479441.integralSum B ρ r T n w) =
      ∑ ij : Fin m × Fin (2 ^ n), c ij * OMA.S_mo_479441.increment B T n ij w := by
    intro w
    have hvec : OMA.S_mo_479441.integralSum B ρ r T n w =
        ∑ i : Fin m, (OMA.S_mo_479441.integralSum B ρ r T n w i) • Pi.single (M := fun _ : Fin m => ℝ) i (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul, mul_comm _ (L (Pi.single _ 1))]
    unfold OMA.S_mo_479441.integralSum
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => by dsimp [c]; ring
  have hprod : (fun w => Complex.exp ((L (OMA.S_mo_479441.integralSum B ρ r T n w) : ℂ) * Complex.I)) =
      fun w => ∏ ij : Fin m × Fin (2 ^ n),
        Complex.exp (((c ij * OMA.S_mo_479441.increment B T n ij w : ℝ) : ℂ) * Complex.I) := by
    ext w
    rw [hL_expand w, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hprod]
  have hind_int := (hB n).1.integral_fun_prod_comp
    (f := fun ij (x : ℝ) => Complex.exp (((c ij * x : ℝ) : ℂ) * Complex.I))
    (fun ij => ((hB n).2 ij).1.aemeasurable)
    (fun ij => (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable)
  rw [hind_int]
  have hfactor : ∀ ij : Fin m × Fin (2 ^ n),
      (∫ w, Complex.exp (((c ij * OMA.S_mo_479441.increment B T n ij w : ℝ) : ℂ) * Complex.I) ∂μ) =
        Complex.exp (-((OMA.S_mo_479441.step T n : ℝ) : ℂ) * ((c ij : ℝ) : ℂ) ^ 2 / 2) := by
    intro ij
    have hmap := integral_map (μ := μ) ((hB n).2 ij).1.aemeasurable
      (f := fun x : ℝ => Complex.exp (((c ij * x : ℝ) : ℂ) * Complex.I))
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable
    rw [← hmap, ((hB n).2 ij).2]
    have hcf : (∫ x : ℝ, Complex.exp (((c ij * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 ((OMA.S_mo_479441.step T n).toNNReal)) =
        charFun (gaussianReal 0 ((OMA.S_mo_479441.step T n).toNNReal)) (c ij) := by
      rw [charFun_apply]
      congr 1
    rw [hcf, charFun_gaussianReal]
    have hv : (((OMA.S_mo_479441.step T n).toNNReal : ℝ) : ℂ) = (OMA.S_mo_479441.step T n : ℂ) := by
      exact_mod_cast Real.coe_toNNReal _ (by unfold OMA.S_mo_479441.step; positivity)
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [hv]; ring
  simp_rw [hfactor, ← Complex.exp_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_mul,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [c]
  push_cast
  ring

lemma tendsto_charFunDual_of_tendsto_Lp2 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ}
    {S : ℕ → Ω → Fin m → ℝ} {Y : Ω → Fin m → ℝ}
    (hS : ∀ n, MemLp (S n) 2 μ) (hY : MemLp Y 2 μ)
    (htend : Tendsto (fun n => (hS n).toLp (S n)) atTop (𝓝 (hY.toLp Y)))
    (L : StrongDual ℝ (Fin m → ℝ)) :
    Tendsto (fun n => charFunDual (Measure.map (S n) μ) L) atTop (𝓝 (charFunDual (Measure.map Y μ) L)) := by
  have heLp_tend : Tendsto (fun n => eLpNorm (S n - Y) 2 μ) atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp htend
    refine h1.congr fun n => eLpNorm_congr_ae ?_
    exact ((hS n).coeFn_toLp.sub hY.coeFn_toLp)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1_tend : Tendsto (fun n => (eLpNorm (S n - Y) 2 μ).toReal) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp heLp_tend
    simpa [Function.comp_def] using h0
  rw [Metric.tendsto_atTop] at h1_tend
  obtain ⟨N, hN⟩ := h1_tend (ε / (‖L‖ + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hS_cf : charFunDual (Measure.map (S n) μ) L =
      ∫ w, Complex.exp ((L (S n w) : ℂ) * Complex.I) ∂μ := by
    have hasm : AEStronglyMeasurable (fun v : Fin m → ℝ => Complex.exp ((L v : ℂ) * Complex.I))
        (Measure.map (S n) μ) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
    rw [charFunDual_apply, integral_map (hS n).aestronglyMeasurable.aemeasurable hasm]
  have hY_cf : charFunDual (Measure.map Y μ) L =
      ∫ w, Complex.exp ((L (Y w) : ℂ) * Complex.I) ∂μ := by
    have hasm : AEStronglyMeasurable (fun v : Fin m → ℝ => Complex.exp ((L v : ℂ) * Complex.I))
        (Measure.map Y μ) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
    rw [charFunDual_apply, integral_map hY.aestronglyMeasurable.aemeasurable hasm]
  rw [dist_eq_norm, hS_cf, hY_cf]
  have hint_S : Integrable (fun w => Complex.exp ((L (S n w) : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound
      (Complex.continuous_exp.comp_aestronglyMeasurable
        ((Complex.continuous_ofReal.comp L.continuous).comp_aestronglyMeasurable
          (hS n).aestronglyMeasurable |>.mul_const Complex.I)) 1
      (ae_of_all _ fun w => by rw [Complex.norm_exp_ofReal_mul_I])
  have hint_Y : Integrable (fun w => Complex.exp ((L (Y w) : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound
      (Complex.continuous_exp.comp_aestronglyMeasurable
        ((Complex.continuous_ofReal.comp L.continuous).comp_aestronglyMeasurable
          hY.aestronglyMeasurable |>.mul_const Complex.I)) 1
      (ae_of_all _ fun w => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← integral_sub hint_S hint_Y]
  have hsub_mem1 : Integrable (fun w => ‖S n w - Y w‖) μ := ((hS n).sub hY).integrable one_le_two |>.norm
  have hle1 : ‖∫ w, (Complex.exp ((L (S n w) : ℂ) * Complex.I) -
      Complex.exp ((L (Y w) : ℂ) * Complex.I)) ∂μ‖ ≤
      ‖L‖ * ∫ w, ‖S n w - Y w‖ ∂μ := by
    calc ‖∫ w, (Complex.exp ((L (S n w) : ℂ) * Complex.I) -
            Complex.exp ((L (Y w) : ℂ) * Complex.I)) ∂μ‖
        ≤ ∫ w, ‖Complex.exp ((L (S n w) : ℂ) * Complex.I) -
            Complex.exp ((L (Y w) : ℂ) * Complex.I)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, ‖L‖ * ‖S n w - Y w‖ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hsub_mem1.const_mul _)
            (ae_of_all _ fun w => ?_)
          calc ‖Complex.exp ((L (S n w) : ℂ) * Complex.I) - Complex.exp ((L (Y w) : ℂ) * Complex.I)‖
              ≤ |L (S n w) - L (Y w)| := norm_cexp_I_sub_le _ _
            _ = ‖L (S n w - Y w)‖ := by rw [← map_sub, Real.norm_eq_abs]
            _ ≤ ‖L‖ * ‖S n w - Y w‖ := L.le_opNorm _
      _ = ‖L‖ * ∫ w, ‖S n w - Y w‖ ∂μ := integral_const_mul _ _
  have hL1_le_L2 : (∫ w, ‖S n w - Y w‖ ∂μ) ≤ (eLpNorm (S n - Y) 2 μ).toReal := by
    have h1 : eLpNorm (S n - Y) 1 μ ≤ eLpNorm (S n - Y) 2 μ := by
      have := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := S n - Y) one_le_two
        ((hS n).sub hY).aestronglyMeasurable
      simpa using this
    have h1_eq : (eLpNorm (S n - Y) 1 μ).toReal = ∫ w, ‖S n w - Y w‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm ((hS n).sub hY |>.integrable one_le_two),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      rfl
    rw [← h1_eq]
    exact ENNReal.toReal_mono ((hS n).sub hY).2.ne h1
  have hbd_n := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hbd_n
  calc ‖∫ w, (Complex.exp ((L (S n w) : ℂ) * Complex.I) -
          Complex.exp ((L (Y w) : ℂ) * Complex.I)) ∂μ‖
      ≤ ‖L‖ * (eLpNorm (S n - Y) 2 μ).toReal :=
        hle1.trans (mul_le_mul_of_nonneg_left hL1_le_L2 (norm_nonneg L))
    _ ≤ ‖L‖ * (ε / (‖L‖ + 1)) := mul_le_mul_of_nonneg_left hbd_n.le (norm_nonneg L)
    _ < (‖L‖ + 1) * (ε / (‖L‖ + 1)) := by
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-! ### Part 4: Cutoff law identification and zero-mode discrepancy -/

lemma cutoffLaw_eq_pi {m : ℕ} (ρ : ℝ → ℝ) (r : Fin m → ℝ) (T : ℝ) :
    OMA.S_mo_479441.cutoffLaw ρ r T =
      Measure.pi (fun i : Fin m => gaussianReal 0 ((OMA.S_mo_479441.cutoff ρ (r i) T ^ 2 / (1 + r i ^ 2)).toNNReal)) := by
  let M : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i => (OMA.S_mo_479441.cutoff ρ (r i) T) • ContinuousLinearMap.proj (R := ℝ) i
  have hM_eq : (fun x : Fin m → ℝ => fun i => OMA.S_mo_479441.cutoff ρ (r i) T * x i) = ⇑M := by
    ext x i; simp [M]
  haveI : IsProbabilityMeasure (Measure.pi (fun i : Fin m => gaussianReal 0 (((1 + r i ^ 2)⁻¹ : ℝ).toNNReal))) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI : IsProbabilityMeasure (OMA.S_mo_479441.cutoffLaw ρ r T) := by
    unfold OMA.S_mo_479441.cutoffLaw
    rw [hM_eq]
    exact Measure.isProbabilityMeasure_map M.continuous.measurable.aemeasurable
  haveI : IsProbabilityMeasure (Measure.pi (fun i : Fin m =>
      gaussianReal 0 ((OMA.S_mo_479441.cutoff ρ (r i) T ^ 2 / (1 + r i ^ 2)).toNNReal))) :=
    Measure.pi.instIsProbabilityMeasure _
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  unfold OMA.S_mo_479441.cutoffLaw
  rw [hM_eq, charFunDual_map M L, charFunDual_pi_gaussianReal, charFunDual_pi_gaussianReal]
  congr 1
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hMi : M (Pi.single i 1) = (OMA.S_mo_479441.cutoff ρ (r i) T) • Pi.single (M := fun _ : Fin m => ℝ) i (1 : ℝ) := by
    ext j
    simp only [M, ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hji
    · subst hji; simp
    · simp
  rw [ContinuousLinearMap.comp_apply, hMi, map_smul, smul_eq_mul]
  have h1 : (((1 + r i ^ 2)⁻¹ : ℝ).toNNReal : ℝ) = (1 + r i ^ 2)⁻¹ :=
    Real.coe_toNNReal _ (by positivity)
  have h2 : ((OMA.S_mo_479441.cutoff ρ (r i) T ^ 2 / (1 + r i ^ 2)).toNNReal : ℝ) =
      OMA.S_mo_479441.cutoff ρ (r i) T ^ 2 / (1 + r i ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  rw [h1, h2]
  push_cast
  ring

end

end OMA_mo_479441

theorem OMA.solution : type_of% @OMA.S_mo_479441.main := by
  intro Ω _ μ _ m B ρ r T hT hr hρ_smooth hρ_supp hρ0 hρ_nonneg hρ_anti hB
  let hMem := fun n => OMA_mo_479441.integralSum_memLp2 B ρ r T hB n
  have hcauchy := OMA_mo_479441.integralSum_cauchy_L2 B hT hr hρ_smooth hρ_supp hB
  obtain ⟨Y_Lp, hY_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  let Y : Ω → Fin m → ℝ := (Y_Lp : Ω → Fin m → ℝ)
  have hY_mem : MemLp Y 2 μ := Lp.memLp Y_Lp
  have hY_ae : AEMeasurable Y μ := hY_mem.aestronglyMeasurable.aemeasurable
  have hY_toLp : hY_mem.toLp Y = Y_Lp := Lp.ext hY_mem.coeFn_toLp
  have hY_tend' : Tendsto (fun n => (hMem n).toLp (OMA.S_mo_479441.integralSum B ρ r T n)) atTop (𝓝 (hY_mem.toLp Y)) :=
    hY_toLp.symm ▸ hY_tend
  have htim : TendstoInMeasure μ (OMA.S_mo_479441.integralSum B ρ r T) atTop Y := by
    have h1 := MeasureTheory.tendstoInMeasure_of_tendsto_Lp hY_tend
    exact h1.congr (fun n => (hMem n).coeFn_toLp) EventuallyEq.rfl
  let v_target : Fin m → ℝ≥0 := fun i =>
    (if r i = 0 then 0 else OMA.S_mo_479441.cutoff ρ (r i) T ^ 2 / (1 + r i ^ 2)).toNNReal
  haveI : IsProbabilityMeasure (Measure.map Y μ) := Measure.isProbabilityMeasure_map hY_ae
  haveI : IsProbabilityMeasure (Measure.pi (fun i : Fin m => gaussianReal 0 (v_target i))) :=
    Measure.pi.instIsProbabilityMeasure _
  have hlaw : Measure.map Y μ = Measure.pi (fun i : Fin m => gaussianReal 0 (v_target i)) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    have hcf_lhs := OMA_mo_479441.tendsto_charFunDual_of_tendsto_Lp2 hMem hY_mem hY_tend' L
    have hcf_rhs : Tendsto (fun n => charFunDual (Measure.map (OMA.S_mo_479441.integralSum B ρ r T n) μ) L)
        atTop (𝓝 (charFunDual (Measure.pi (fun i : Fin m => gaussianReal 0 (v_target i))) L)) := by
      simp_rw [OMA_mo_479441.charFunDual_integralSum B ρ r T hT hB _ L,
        OMA_mo_479441.charFunDual_pi_gaussianReal]
      refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
      refine (Tendsto.div_const ?_ (2 : ℂ))
      refine Tendsto.neg ?_
      refine tendsto_finset_sum Finset.univ fun i _ => ?_
      refine Tendsto.mul_const _ ?_
      have hcont_sq : Continuous (fun t => OMA.S_mo_479441.integratorWeight ρ (r i) t ^ 2) :=
        (OMA_mo_479441.continuous_integratorWeight hρ_smooth hρ_supp (hr i)).pow 2
      have hriem := OMA_mo_479441.tendsto_dyadic_riemann_sum hcont_sq hT
      rw [OMA_mo_479441.integral_integratorWeight_sq hρ_smooth hρ_supp hρ_nonneg hρ_anti (hr i) hT] at hriem
      have hv_coe : ((v_target i : ℝ)) =
          if r i = 0 then 0 else OMA.S_mo_479441.cutoff ρ (r i) T ^ 2 / (1 + r i ^ 2) := by
        dsimp [v_target]
        refine Real.coe_toNNReal _ ?_
        split_ifs
        · exact le_rfl
        · positivity
      rw [hv_coe]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hriem
    exact tendsto_nhds_unique hcf_lhs hcf_rhs
  have hiff : Measure.map Y μ = OMA.S_mo_479441.cutoffLaw ρ r T ↔ ∀ i, 0 < r i := by
    rw [hlaw, OMA_mo_479441.cutoffLaw_eq_pi]
    constructor
    · intro heq i
      by_contra hnot
      have hri0 : r i = 0 := le_antisymm (not_lt.mp hnot) (hr i)
      have hcf := congrArg (fun ν => charFunDual ν (ContinuousLinearMap.proj (R := ℝ) i)) heq
      rw [OMA_mo_479441.charFunDual_pi_gaussianReal, OMA_mo_479441.charFunDual_pi_gaussianReal] at hcf
      have hproj : ∀ j : Fin m, ContinuousLinearMap.proj (R := ℝ) i (Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ)) = if j = i then 1 else 0 := by
        intro j; simp [Pi.single_apply, eq_comm]
      have hlhs_sum : (∑ j : Fin m, ((v_target j : ℝ) : ℂ) *
          ((ContinuousLinearMap.proj (R := ℝ) i (Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ)) : ℝ) : ℂ) ^ 2) = 0 := by
        simp_rw [hproj]
        rw [Finset.sum_eq_single i]
        · simp [v_target, hri0]
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hrhs_sum : (∑ j : Fin m, (((OMA.S_mo_479441.cutoff ρ (r j) T ^ 2 / (1 + r j ^ 2)).toNNReal : ℝ) : ℂ) *
          ((ContinuousLinearMap.proj (R := ℝ) i (Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ)) : ℝ) : ℂ) ^ 2) = 1 := by
        simp_rw [hproj]
        rw [Finset.sum_eq_single i]
        · simp [hri0, OMA_mo_479441.cutoff_zero_r, hρ0]
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hlhs_sum, hrhs_sum] at hcf
      simp only [neg_zero, zero_div, Complex.exp_zero] at hcf
      have hre := congrArg Complex.re hcf
      have hre_rhs : (Complex.exp (-(1 : ℂ) / 2)).re = Real.exp (-1 / 2) := by
        rw [show -(1 : ℂ) / 2 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
      rw [Complex.one_re, hre_rhs] at hre
      have hlt : Real.exp (-1 / 2) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by norm_num)
      linarith
    · intro hpos
      congr 1; ext i
      simp [v_target, (hpos i).ne']
  exact ⟨Y, hY_ae, htim, hlaw, hiff⟩

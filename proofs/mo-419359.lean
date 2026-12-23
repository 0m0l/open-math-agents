import OMAStatements.S_mo_419359
import Mathlib

/-! Disproof of MathOverflow 419359 as stated. Take u = sum over k of 2^-(k+1) times a fixed bump centred at 4^(k+1) e_0. The bumps have disjoint supports, so u is smooth and u and its derivative are square integrable. A radial majorant v satisfies v^2 >= 4^-(k+1) on the shell of radius 4^(k+1) and width 1. That shell has volume at least 3 * 16^(k+1) times the volume of the unit ball, so the integral of v^2 is infinite. -/

namespace OMA.P419359

open Metric MeasureTheory

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def e0 : E := EuclideanSpace.single 0 1

noncomputable def R (k : ℕ) : ℝ := 4 ^ (k + 1)

noncomputable def c (k : ℕ) : E := R k • e0

noncomputable def a (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

noncomputable def T (k : ℕ) (x : E) : ℝ := a k * φ (x - c k)

noncomputable def u (x : E) : ℝ := ∑' k, T k x

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

lemma R_pos (k : ℕ) : 0 < R k := by unfold R; positivity

lemma sep (j k : ℕ) (h : j ≠ k) : 4 ≤ ‖c j - c k‖ := by
  have hn : ‖c j - c k‖ = |R j - R k| := by
    rw [c, c, ← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
  rw [hn]
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : R j * 4 ≤ R k := by
      unfold R
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 4 ≤ R j := by unfold R; exact le_self_pow₀ (by norm_num) (by omega)
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have : R k * 4 ≤ R j := by
      unfold R
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 4 ≤ R k := by unfold R; exact le_self_pow₀ (by norm_num) (by omega)
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

lemma T_eq_zero (j : ℕ) (y : E) (h : 1 ≤ ‖y - c j‖) : T j y = 0 := by
  unfold T
  rw [φ.zero_of_le_dist (by simpa [φ, dist_zero_right] using h), mul_zero]

lemma local_single (x : E) : ∃ k, ∀ y ∈ ball x 1, ∀ j, j ≠ k → T j y = 0 := by
  by_cases hx : ∃ k, ‖x - c k‖ < 2
  · obtain ⟨k, hk⟩ := hx
    refine ⟨k, fun y hy j hj => T_eq_zero j y ?_⟩
    by_contra hlt
    push Not at hlt
    rw [mem_ball, dist_eq_norm] at hy
    have h1 : ‖x - c j‖ < 2 := by
      calc ‖x - c j‖ = ‖(x - y) + (y - c j)‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y - c j‖ := norm_add_le _ _
        _ < 2 := by rw [norm_sub_rev] at hy; linarith
    have h2 : ‖c j - c k‖ < 4 := by
      calc ‖c j - c k‖ = ‖(x - c k) - (x - c j)‖ := by congr 1; abel
        _ ≤ ‖x - c k‖ + ‖x - c j‖ := norm_sub_le _ _
        _ < 4 := by linarith
    linarith [sep j k hj]
  · push Not at hx
    refine ⟨0, fun y hy j _ => T_eq_zero j y ?_⟩
    rw [mem_ball, dist_eq_norm] at hy
    have := hx j
    have h3 : ‖x - c j‖ ≤ ‖x - y‖ + ‖y - c j‖ := by
      calc ‖x - c j‖ = ‖(x - y) + (y - c j)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at hy
    linarith

lemma u_local (x : E) : ∃ k, ∀ y ∈ ball x 1, u y = T k y ∧ ∀ j, j ≠ k → T j y = 0 := by
  obtain ⟨k, hk⟩ := local_single x
  exact ⟨k, fun y hy => ⟨tsum_eq_single k (fun j hj => hk y hy j hj), hk y hy⟩⟩

lemma T_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (T k) :=
  contDiff_const.mul (φ.contDiff.comp (contDiff_id.sub contDiff_const))

lemma u_contDiff : ContDiff ℝ (⊤ : ℕ∞) u := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨k, hk⟩ := u_local x
  exact (T_contDiff k).contDiffAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (ball_mem_nhds x one_pos) (fun y hy => (hk y hy).1))

lemma lint_single (G : ℕ → E → ℝ) (hmeas : ∀ j, Measurable (G j)) (F : E → ℝ)
    (hF : ∀ x, ∃ k, F x = G k x ∧ ∀ j, j ≠ k → G j x = 0) :
    ∫⁻ x, ENNReal.ofReal (F x) = ∑' j, ∫⁻ x, ENNReal.ofReal (G j x) := by
  have h : ∀ x, ENNReal.ofReal (F x) = ∑' j, ENNReal.ofReal (G j x) := by
    intro x
    obtain ⟨k, hk, hz⟩ := hF x
    rw [hk, tsum_eq_single k (fun j hj => by rw [hz j hj, ENNReal.ofReal_zero])]
  simp_rw [h]
  rw [lintegral_tsum (fun j => (hmeas j).ennreal_ofReal.aemeasurable)]

lemma a_ne (k : ℕ) : a k ≠ 0 := by unfold a; positivity

lemma tsum_a_sq_lt_top : ∑' j, ENNReal.ofReal (a j ^ 2) < ⊤ := by
  have hs : Summable (fun j => a j ^ 2) := by
    have : (fun j => a j ^ 2) = fun j : ℕ => (1 / 4) * (1 / 4 : ℝ) ^ j := by
      funext j; unfold a
      rw [← pow_mul, show (j + 1) * 2 = 2 * j + 2 by ring, pow_add, pow_mul]
      norm_num
      ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

lemma lint_trans (k : ℕ) (f : E → ℝ) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (a k ^ 2 * f (x - c k)) =
      ENNReal.ofReal (a k ^ 2) * ∫⁻ x, ENNReal.ofReal (f x) := by
  rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (a k ^ 2 * f z)) (c k)]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg (a k))]
  rw [lintegral_const_mul _ hf.ennreal_ofReal]

lemma finite_of_cpt (f : E → ℝ) (hc : Continuous f) (hs : HasCompactSupport f) :
    ∫⁻ x, ENNReal.ofReal (f x) < ⊤ :=
  (hc.integrable_of_hasCompactSupport hs).lintegral_lt_top

lemma integrable_of_bound (F : E → ℝ) (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x) (f : E → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (G : ℕ → E → ℝ) (hG : ∀ j x, G j x = a j ^ 2 * f (x - c j))
    (hsingle : ∀ x, ∃ k, F x = G k x ∧ ∀ j, j ≠ k → G j x = 0) : Integrable F := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
  have hmeas : ∀ j, Measurable (G j) := by
    intro j
    have : G j = fun x => a j ^ 2 * f (x - c j) := funext (hG j)
    rw [this]
    exact (continuous_const.mul (hfc.comp (continuous_id.sub continuous_const))).measurable
  rw [lint_single G hmeas F hsingle]
  simp_rw [hG]
  simp_rw [lint_trans _ f hfc.measurable]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top tsum_a_sq_lt_top (finite_of_cpt f hfc hfs)

lemma u_sq_integrable : Integrable (fun x => u x ^ 2) := by
  have hs : HasCompactSupport ((fun t : ℝ => t ^ 2) ∘ φ) :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) φ.hasCompactSupport (by norm_num)
  have hc : Continuous ((fun t : ℝ => t ^ 2) ∘ φ) := φ.continuous.pow 2
  refine integrable_of_bound (fun x => u x ^ 2) (u_contDiff.continuous.pow 2)
    (fun x => sq_nonneg _) _ hc hs (fun j x => T j x ^ 2) ?_ ?_
  · intro j x; unfold T; rw [mul_pow]; rfl
  · intro x
    obtain ⟨k, hk⟩ := u_local x
    obtain ⟨h1, h2⟩ := hk x (mem_ball_self one_pos)
    exact ⟨k, by rw [h1], fun j hj => by rw [h2 j hj]; ring⟩

lemma fderiv_T (k : ℕ) (x : E) : fderiv ℝ (T k) x = a k • fderiv ℝ φ (x - c k) := by
  have hd : DifferentiableAt ℝ (fun y => φ (y - c k)) x :=
    (φ.contDiff (n := 1).differentiable (by norm_num) _).comp x
      (differentiableAt_id.sub (differentiableAt_const _))
  have : T k = fun y => a k * φ (y - c k) := rfl
  rw [this, fderiv_const_mul hd, fderiv_comp_sub]

lemma Du_sq_integrable : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff
  have hs : HasCompactSupport ((fun L : E →L[ℝ] ℝ => ‖L‖ ^ 2) ∘ fderiv ℝ φ) :=
    HasCompactSupport.comp_left (g := fun L : E →L[ℝ] ℝ => ‖L‖ ^ 2)
      (φ.hasCompactSupport.fderiv (𝕜 := ℝ)) (by simp)
  have hc : Continuous ((fun L : E →L[ℝ] ℝ => ‖L‖ ^ 2) ∘ fderiv ℝ φ) :=
    (hφ1.continuous_fderiv (by norm_num)).norm.pow 2
  refine integrable_of_bound (fun x => ‖fderiv ℝ u x‖ ^ 2)
    ((u_contDiff.continuous_fderiv (by simp)).norm.pow 2)
    (fun x => sq_nonneg _) _ hc hs (fun j x => a j ^ 2 * ‖fderiv ℝ φ (x - c j)‖ ^ 2) ?_ ?_
  · intro j x; rfl
  · intro x
    obtain ⟨k, hk⟩ := u_local x
    refine ⟨k, ?_, fun j hj => ?_⟩
    · have hev : u =ᶠ[nhds x] T k :=
        Filter.eventually_of_mem (ball_mem_nhds x one_pos) (fun y hy => (hk y hy).1)
      rw [hev.fderiv_eq, fderiv_T, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · have hev : (fun y => φ (y - c j)) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        refine Filter.eventually_of_mem (ball_mem_nhds x one_pos) (fun y hy => ?_)
        have := (hk y hy).2 j hj
        unfold T at this
        exact (mul_eq_zero.mp this).resolve_left (a_ne j)
      have : fderiv ℝ φ (x - c j) = 0 := by
        rw [← fderiv_comp_sub (f := fun z => φ z), hev.fderiv_eq, fderiv_const_apply]
      rw [this, norm_zero]
      ring

def A (k : ℕ) : Set E := {x | R k - 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R k + 1 / 2}

lemma A_meas (k : ℕ) : MeasurableSet (A k) :=
  ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet

lemma norm_smul_e0 (t : ℝ) : ‖t • e0‖ = |t| := by
  rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]

lemma u_shell (k : ℕ) (x : E) (hx : x ∈ A k) : u (‖x‖ • e0) = a k := by
  set y : E := ‖x‖ • e0
  have hy : y - c k = (‖x‖ - R k) • e0 := by simp only [y, c, sub_smul]
  have h1 : φ (y - c k) = 1 := by
    apply φ.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, hy, norm_smul_e0, abs_le]
    obtain ⟨h1, h2⟩ := hx
    have hrin : φ.rIn = 1 / 2 := rfl
    rw [hrin]
    constructor <;> linarith
  have hT : T k y = a k := by unfold T; rw [h1, mul_one]
  obtain ⟨k', hk'⟩ := u_local y
  obtain ⟨hu, hz⟩ := hk' y (mem_ball_self one_pos)
  by_cases hkk : k = k'
  · rw [hu, ← hkk, hT]
  · exact absurd (hz k hkk) (by rw [hT]; exact a_ne k)

lemma A_disj (j k : ℕ) (x : E) (hj : x ∈ A j) (hk : x ∈ A k) : j = k := by
  by_contra h
  have hs := sep j k h
  rw [c, c, ← sub_smul, norm_smul_e0] at hs
  obtain ⟨h1, h2⟩ := hj
  obtain ⟨h3, h4⟩ := hk
  rcases abs_cases (R j - R k) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] at hs <;> linarith

lemma a_R (k : ℕ) : 1 ≤ a k * R k := by
  unfold a R
  rw [← mul_pow]
  norm_num
  exact one_le_pow₀ (by norm_num)

lemma vol_A (k : ℕ) :
    ENNReal.ofReal 3 * volume (ball (0 : E) 1) ≤ ENNReal.ofReal (a k ^ 2) * volume (A k) := by
  have hR : 4 ≤ R k := by unfold R; exact le_self_pow₀ (by norm_num) (by omega)
  have hA : A k = closedBall (0 : E) (R k + 1 / 2) \ ball 0 (R k - 1 / 2) := by
    ext x
    simp only [A, Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right,
      not_lt]
    tauto
  have hfr : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hV : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hle := le_measure_sdiff (μ := volume) (s₁ := closedBall (0 : E) (R k + 1 / 2))
    (s₂ := ball (0 : E) (R k - 1 / 2))
  rw [← hA, Measure.addHaar_closedBall (μ := volume) (0 : E) (show 0 ≤ R k + 1 / 2 by linarith),
    Measure.addHaar_ball (μ := volume) (0 : E) (show 0 ≤ R k - 1 / 2 by linarith),
    hfr, ← ENNReal.sub_mul (fun _ _ => hV), ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) 3)] at hle
  calc ENNReal.ofReal 3 * volume (ball (0 : E) 1)
      ≤ ENNReal.ofReal (a k ^ 2 * ((R k + 1 / 2) ^ 3 - (R k - 1 / 2) ^ 3)) *
          volume (ball (0 : E) 1) := by
        gcongr
        have := a_R k
        have hak : 0 < a k := by unfold a; positivity
        nlinarith
    _ = ENNReal.ofReal (a k ^ 2) * (ENNReal.ofReal ((R k + 1 / 2) ^ 3 - (R k - 1 / 2) ^ 3) *
          volume (ball (0 : E) 1)) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    _ ≤ _ := by gcongr

end OMA.P419359

open MeasureTheory OMA.P419359 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419359.main) := by
  intro h
  obtain ⟨v, hrad, hv2, hle⟩ := h u u_contDiff u_sq_integrable Du_sq_integrable
  have hfin : ∫⁻ x, ENNReal.ofReal (v x ^ 2) < ⊤ := hv2.integrable_sq.lintegral_lt_top
  have hpt : ∀ x, ∑' k, (A k).indicator (fun _ => ENNReal.ofReal (a k ^ 2)) x ≤
      ENNReal.ofReal (v x ^ 2) := by
    intro x
    by_cases hx : ∃ k, x ∈ A k
    · obtain ⟨k, hk⟩ := hx
      rw [tsum_eq_single k (fun j hj => Set.indicator_of_notMem
        (fun hj' => hj (A_disj j k x hj' hk)) _), Set.indicator_of_mem hk]
      apply ENNReal.ofReal_le_ofReal
      have h1 := hle (‖x‖ • e0)
      rw [u_shell k x hk, hrad (‖x‖ • e0) x (by rw [norm_smul_e0, abs_norm])] at h1
      have hak : 0 < a k := by unfold a; positivity
      rw [abs_of_pos hak] at h1
      nlinarith [abs_nonneg (v x), sq_abs (v x)]
    · push Not at hx
      simp [Set.indicator_of_notMem (hx _)]
  have hlow : ∑' k, ENNReal.ofReal (a k ^ 2) * volume (A k) ≤ ∫⁻ x, ENNReal.ofReal (v x ^ 2) := by
    calc ∑' k, ENNReal.ofReal (a k ^ 2) * volume (A k)
        = ∑' k, ∫⁻ x, (A k).indicator (fun _ => ENNReal.ofReal (a k ^ 2)) x := by
          congr 1; funext k; rw [lintegral_indicator_const (A_meas k)]
      _ = ∫⁻ x, ∑' k, (A k).indicator (fun _ => ENNReal.ofReal (a k ^ 2)) x := by
          rw [lintegral_tsum (fun k => (measurable_const.indicator (A_meas k)).aemeasurable)]
      _ ≤ _ := lintegral_mono hpt
  have htop : ∑' k : ℕ, ENNReal.ofReal 3 * volume (Metric.ball (0 : E) 1) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero
      (mul_ne_zero (by norm_num) (Metric.measure_ball_pos _ _ one_pos).ne')
  have := (ENNReal.tsum_le_tsum vol_A).trans hlow
  rw [htop, top_le_iff] at this
  rw [this] at hfin
  exact lt_irrefl _ hfin

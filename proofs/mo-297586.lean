import OMAStatements.S_mo_297586
import Mathlib

/- Idea: for x0 in the half ball put A_m(r) = integral of f (x0 + r y) (1 - |y|^2)_+^m dy. Differentiating
under the integral and one integration by parts (the gradient of (1 - |y|^2)_+^(m+1) is
-2 (m+1) (1 - |y|^2)_+^m y) give A_m'(r) = r / (2 (m+1)) * integral of (Laplacian f)(x0 + r y)
(1 - |y|^2)_+^(m+1) dy, which is at least l r / (2 (m+1)) A_(m+1)(r). So A_2 is nondecreasing, A_1' is at
least a constant times l r f(x0), and A_1(1/4) is bounded by the L2 bound. Hence f(x0) is at most C0 / l. -/

namespace OMA.P_mo_297586

open MeasureTheory Metric Filter
open scoped ContDiff Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- truncated power kernel -/
noncomputable def q (n m : ℕ) (y : E n) : ℝ := (max (1 - ‖y‖ ^ 2) 0) ^ m

lemma q_cont (n m : ℕ) : Continuous (q n m) := by
  unfold q
  fun_prop

lemma q_nonneg (n m : ℕ) (y : E n) : 0 ≤ q n m y := pow_nonneg (le_max_right _ _) _

lemma q_le_one (n m : ℕ) (y : E n) : q n m y ≤ 1 := by
  unfold q
  apply pow_le_one₀ (le_max_right _ _)
  apply max_le _ zero_le_one
  nlinarith [sq_nonneg ‖y‖]

lemma q_zero_of_le (n m : ℕ) (hm : 1 ≤ m) (y : E n) (hy : 1 ≤ ‖y‖) : q n m y = 0 := by
  unfold q
  have : max (1 - ‖y‖ ^ 2) 0 = 0 := max_eq_right (by nlinarith)
  rw [this, zero_pow (by omega)]

lemma q_support (n m : ℕ) (hm : 1 ≤ m) : Function.support (q n m) ⊆ closedBall 0 1 := by
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hy (q_zero_of_le n m hm y (le_of_lt (not_le.1 h)))

lemma q_compact (n m : ℕ) (hm : 1 ≤ m) : HasCompactSupport (q n m) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) (fun y hy => by
    apply q_zero_of_le n m hm y
    rw [mem_closedBall, dist_zero_right] at hy
    exact le_of_lt (not_le.1 hy))

lemma q_tsupport (n m : ℕ) (hm : 1 ≤ m) : tsupport (q n m) ⊆ closedBall 0 1 :=
  closure_minimal (q_support n m hm) isClosed_closedBall

/-- products with the kernel are integrable -/
lemma int_mul_q (n m : ℕ) (hm : 1 ≤ m) (G : E n → ℝ) (hG : ContinuousOn G (closedBall 0 1)) :
    Integrable (fun y => G y * q n m y) := by
  have h1 : IntegrableOn (fun y => G y * q n m y) (closedBall 0 1) :=
    (hG.mul (q_cont n m).continuousOn).integrableOn_compact (isCompact_closedBall 0 1)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro y hy
  apply q_support n m hm
  intro h0
  exact hy (by simp [h0])

lemma hpow_deriv (m : ℕ) (hm : 1 ≤ m) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ (m + 1)) ((m + 1) * (max s 0) ^ m) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have he : (fun t : ℝ => (max t 0) ^ (m + 1)) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_right (le_of_lt ht), zero_pow (by omega)]
    rw [max_eq_right (le_of_lt h), zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he
  · subst h
    rw [max_self, zero_pow (by omega), mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun h : ℝ => (max h 0) ^ (m + 1)) =O[𝓝 0] fun h => h ^ 2 := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [Real.ball_eq_Ioo] at ht
      have h1 : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : 0 ≤ max t 0 := le_max_right _ _
      have h3 : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h2 _), one_mul, abs_pow]
      calc (max t 0) ^ (m + 1) ≤ |t| ^ (m + 1) := pow_le_pow_left₀ h2 h3 _
        _ ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) h1.le (by omega)
    have h4 := hb.trans_isLittleO (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (by norm_num : 1 < 2))
    simpa using h4
  · have he : (fun t : ℝ => (max t 0) ^ (m + 1)) =ᶠ[𝓝 s] fun t => t ^ (m + 1) := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left (le_of_lt h)]
    have h5 := (hasDerivAt_pow (m + 1) s).congr_of_eventuallyEq he
    simpa using h5

lemma q_fderiv (n m : ℕ) (hm : 1 ≤ m) (y : E n) :
    HasFDerivAt (q n (m + 1))
      ((((m : ℝ) + 1) * q n m y) • (-((2 : ℕ) • (innerSL ℝ y : E n →L[ℝ] ℝ)))) y := by
  have h1 : HasFDerivAt (fun y : E n => 1 - ‖y‖ ^ 2) (-((2 : ℕ) • (innerSL ℝ y : E n →L[ℝ] ℝ))) y :=
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_sub 1
  have h2 := (hpow_deriv m hm (1 - ‖y‖ ^ 2)).comp_hasFDerivAt y h1
  exact h2

noncomputable abbrev ee (n : ℕ) (i : Fin n) : E n := EuclideanSpace.basisFun (Fin n) ℝ i

lemma f_diff (n : ℕ) (f : E n → ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 1)) (x : E n)
    (hx : x ∈ ball (0 : E n) 1) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

lemma fd_smooth (n : ℕ) (f : E n → ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 1)) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) (ball (0 : E n) 1) :=
  hf.fderiv_of_isOpen isOpen_ball (by simp)

lemma pd_smooth (n : ℕ) (f : E n → ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 1)) (i : Fin n) :
    ContDiffOn ℝ ∞ (OMA.S_mo_297586.partialD i f) (ball 0 1) :=
  (fd_smooth n f hf).clm_apply contDiffOn_const

lemma lap_cont (n : ℕ) (f : E n → ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 1)) :
    ContinuousOn (OMA.S_mo_297586.lap f) (ball 0 1) := by
  unfold OMA.S_mo_297586.lap
  exact continuousOn_finsetSum _ fun i _ => (pd_smooth n _ (pd_smooth n f hf i) i).continuousOn

lemma aff_mem (n : ℕ) (x0 y : E n) (r : ℝ) (hx0 : ‖x0‖ < 1 / 2) (hr : |r| < 3 / 8) (hy : ‖y‖ ≤ 1) :
    x0 + r • y ∈ ball (0 : E n) 1 := by
  rw [mem_ball, dist_zero_right]
  calc ‖x0 + r • y‖ ≤ ‖x0‖ + ‖r • y‖ := norm_add_le _ _
    _ = ‖x0‖ + |r| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ < 1 := by nlinarith [abs_nonneg r, norm_nonneg y]

lemma aff_mem' (n : ℕ) (x0 y : E n) (r : ℝ) (hx0 : ‖x0‖ < 1 / 2) (hr : |r| < 3 / 8) (hy : ‖y‖ ≤ 1) :
    x0 + r • y ∈ closedBall (0 : E n) (7 / 8) := by
  rw [mem_closedBall, dist_zero_right]
  calc ‖x0 + r • y‖ ≤ ‖x0‖ + ‖r • y‖ := norm_add_le _ _
    _ = ‖x0‖ + |r| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 7 / 8 := by nlinarith [abs_nonneg r, norm_nonneg y]

lemma comp_cont (n : ℕ) {F : Type*} [TopologicalSpace F] (G : E n → F)
    (hG : ContinuousOn G (ball 0 1)) (x0 : E n)
    (r : ℝ) (hx0 : ‖x0‖ < 1 / 2) (hr : |r| < 3 / 8) :
    ContinuousOn (fun y => G (x0 + r • y)) (closedBall 0 1) :=
  hG.comp (by fun_prop : Continuous fun y : E n => x0 + r • y).continuousOn
    (fun y hy => aff_mem n x0 y r hx0 hr (by simpa using hy))

lemma A_deriv (n m : ℕ) (hm : 1 ≤ m) (f : E n → ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 1)) (x0 : E n)
    (hx0 : ‖x0‖ < 1 / 2) (r : ℝ) (hr : |r| < 3 / 8) :
    HasDerivAt (fun r => ∫ y, f (x0 + r • y) * q n m y)
      ((r / (2 * ((m : ℝ) + 1))) * ∫ y, OMA.S_mo_297586.lap f (x0 + r • y) * q n (m + 1) y) r := by
  have hfdc : ContinuousOn (fderiv ℝ f) (ball (0 : E n) 1) := (fd_smooth n f hf).continuousOn
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : E n) (7 / 8)).exists_bound_of_continuousOn
    (hfdc.mono (closedBall_subset_ball (by norm_num)))
  have hs : {t : ℝ | |t| < 3 / 8} ∈ 𝓝 r := (isOpen_lt continuous_abs continuous_const).mem_nhds hr
  have hcl : ∀ y : E n, ‖y‖ ≤ 1 → y ∈ closedBall (0 : E n) 1 := fun y hy => by simpa using hy
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (E n)))
    (F := fun r y => f (x0 + r • y) * q n m y)
    (F' := fun r y => (fderiv ℝ f (x0 + r • y)) y * q n m y) (x₀ := r)
    (bound := fun y => C1 * q n m y) (s := {t : ℝ | |t| < 3 / 8}) hs
    (by
      filter_upwards [hs] with t ht
      exact (int_mul_q n m hm _ (comp_cont n f hf.continuousOn x0 t hx0 ht)).aestronglyMeasurable)
    (int_mul_q n m hm _ (comp_cont n f hf.continuousOn x0 r hx0 hr))
    ((int_mul_q n m hm (fun y => (fderiv ℝ f (x0 + r • y)) y)
      ((comp_cont n (fderiv ℝ f) hfdc x0 r hx0 hr).clm_apply continuousOn_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y t ht => by
      by_cases hy : ‖y‖ ≤ 1
      · rw [norm_mul, Real.norm_of_nonneg (q_nonneg n m y)]
        apply mul_le_mul_of_nonneg_right _ (q_nonneg n m y)
        have h1 := hC1 _ (aff_mem' n x0 y t hx0 ht hy)
        have h2 := (fderiv ℝ f (x0 + t • y)).le_opNorm y
        have h3 : 0 ≤ ‖fderiv ℝ f (x0 + t • y)‖ := norm_nonneg _
        nlinarith [norm_nonneg y]
      · rw [q_zero_of_le n m hm y (le_of_lt (not_le.1 hy))]
        simp)
    (((q_cont n m).integrable_of_hasCompactSupport (q_compact n m hm)).const_mul C1)
    (Filter.Eventually.of_forall fun y t ht => by
      by_cases hy : ‖y‖ ≤ 1
      · have hfz := (f_diff n f hf _ (aff_mem n x0 y t hx0 ht hy)).hasFDerivAt
        have hc : HasDerivAt (fun t : ℝ => x0 + t • y) y t := by
          simpa using ((hasDerivAt_id t).smul_const y).const_add x0
        exact (hfz.comp_hasDerivAt t hc).mul_const (q n m y)
      · simp only [q_zero_of_le n m hm y (le_of_lt (not_le.1 hy)), mul_zero]
        exact hasDerivAt_const t 0)
  -- integration by parts
  have hfd : ∀ (i : Fin n) (y : E n),
      fderiv ℝ (fun y => OMA.S_mo_297586.partialD i f (x0 + r • y)) y (ee n i) * q n (m + 1) y =
      (r * OMA.S_mo_297586.partialD i (OMA.S_mo_297586.partialD i f) (x0 + r • y)) *
        q n (m + 1) y := by
    intro i y
    by_cases hy : ‖y‖ ≤ 1
    · congr 1
      have h1 := (f_diff n _ (pd_smooth n f hf i) _ (aff_mem n x0 y r hx0 hr hy)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : E n => x0 + r • y) (r • ContinuousLinearMap.id ℝ (E n)) y :=
        ((hasFDerivAt_id y).const_smul r).const_add x0
      have h3 := (h1.comp y h2).fderiv
      change fderiv ℝ ((OMA.S_mo_297586.partialD i f) ∘ fun y => x0 + r • y) y (ee n i) = _
      rw [h3]
      simp [OMA.S_mo_297586.partialD]
    · rw [q_zero_of_le n (m + 1) (by omega) y (le_of_lt (not_le.1 hy))]
      simp
  have hfg' : ∀ i : Fin n, Integrable (fun y =>
      OMA.S_mo_297586.partialD i f (x0 + r • y) * fderiv ℝ (q n (m + 1)) y (ee n i)) := by
    intro i
    have h := int_mul_q n m hm
      (fun y => OMA.S_mo_297586.partialD i f (x0 + r • y) * (-(2 * ((m : ℝ) + 1)) * inner ℝ y (ee n i)))
      ((comp_cont n _ (pd_smooth n f hf i).continuousOn x0 r hx0 hr).mul (by fun_prop))
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only []
    rw [(q_fderiv n m hm y).fderiv]
    simp
    ring
  have hf'g : ∀ i : Fin n, Integrable (fun y =>
      fderiv ℝ (fun y => OMA.S_mo_297586.partialD i f (x0 + r • y)) y (ee n i) * q n (m + 1) y) := by
    intro i
    rw [funext (hfd i)]
    exact int_mul_q n (m + 1) (by omega) _
      (continuousOn_const.mul (comp_cont n _ (pd_smooth n _ (pd_smooth n f hf i) i).continuousOn x0 r hx0 hr))
  have hi : ∀ i : Fin n,
      ∫ y, OMA.S_mo_297586.partialD i f (x0 + r • y) * fderiv ℝ (q n (m + 1)) y (ee n i) =
      -∫ y, fderiv ℝ (fun y => OMA.S_mo_297586.partialD i f (x0 + r • y)) y (ee n i) * q n (m + 1) y := by
    intro i
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hf'g i) (hfg' i)
      (int_mul_q n (m + 1) (by omega) _ (comp_cont n _ (pd_smooth n f hf i).continuousOn x0 r hx0 hr))
      ?_ (fun y _ => (q_fderiv n m hm y).differentiableAt)
    intro y hy
    have hy1 : ‖y‖ ≤ 1 := by simpa using q_tsupport n (m + 1) (by omega) hy
    exact ((f_diff n _ (pd_smooth n f hf i) _ (aff_mem n x0 y r hx0 hr hy1))).comp y
      (by fun_prop : DifferentiableAt ℝ (fun y : E n => x0 + r • y) y)
  have e1 : ∀ y : E n, (fderiv ℝ f (x0 + r • y)) y * q n m y =
      -(1 / (2 * ((m : ℝ) + 1))) *
        ∑ i, OMA.S_mo_297586.partialD i f (x0 + r • y) * fderiv ℝ (q n (m + 1)) y (ee n i) := by
    intro y
    have hL : ∀ L : E n →L[ℝ] ℝ, L y = ∑ i, inner ℝ (ee n i) y * L (ee n i) := by
      intro L
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' y]
      simp [map_sum]
    have hy1 : (fderiv ℝ f (x0 + r • y)) y =
        ∑ i, inner ℝ (ee n i) y * OMA.S_mo_297586.partialD i f (x0 + r • y) :=
      hL (fderiv ℝ f (x0 + r • y))
    have hm0 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
    rw [hy1, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(q_fderiv n m hm y).fderiv]
    simp [real_inner_comm]
    field_simp
  have e2 : ∀ y : E n, OMA.S_mo_297586.lap f (x0 + r • y) * q n (m + 1) y * r =
      ∑ i, fderiv ℝ (fun y => OMA.S_mo_297586.partialD i f (x0 + r • y)) y (ee n i) * q n (m + 1) y := by
    intro y
    simp only [hfd]
    unfold OMA.S_mo_297586.lap
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hP : ∫ y, (fderiv ℝ f (x0 + r • y)) y * q n m y =
      (r / (2 * ((m : ℝ) + 1))) * ∫ y, OMA.S_mo_297586.lap f (x0 + r • y) * q n (m + 1) y := by
    have hm0 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
    rw [integral_congr_ae (Filter.Eventually.of_forall e1), integral_const_mul,
      integral_finsetSum _ (fun i _ => hfg' i)]
    simp_rw [hi]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hf'g i)]
    simp_rw [← e2]
    rw [integral_mul_const]
    field_simp
  rw [← hP]
  exact key.2

lemma key (n : ℕ) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (g : E n → ℝ) (l : ℝ), 1 ≤ l →
    ContDiffOn ℝ ∞ g (ball 0 1) →
    (∀ x ∈ ball (0 : E n) 1, 0 ≤ g x) →
    (IntegrableOn (fun x => |g x| ^ 2) (ball 0 1) ∧ (∫ x in ball 0 1, |g x| ^ 2) ≤ 1) →
    (∀ x ∈ ball (0 : E n) 1, l * g x ≤ OMA.S_mo_297586.lap g x) →
    ∀ x ∈ ball (0 : E n) (1 / 2), g x ≤ C0 / l := by
  have hc2 : 0 < ∫ y, q n 2 y :=
    (q_cont n 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (q_compact n 2 (by norm_num))
      (q_nonneg n 2) (x := 0) (by simp [q])
  have hc1 : 0 ≤ ∫ y, q n 1 y := integral_nonneg (q_nonneg n 1)
  have hqi : Integrable (q n 1) :=
    (q_cont n 1).integrable_of_hasCompactSupport (q_compact n 1 le_rfl)
  have hpn : (0 : ℝ) < (((1 : ℝ) / 4) ^ n)⁻¹ := by positivity
  refine ⟨128 * (((∫ y, q n 1 y) + (((1 : ℝ) / 4) ^ n)⁻¹) / 2) / ∫ y, q n 2 y, by positivity, ?_⟩
  intro g l hl hg hpos hint hlap x hx
  have hl0 : 0 < l := by linarith
  have hx0 : ‖x‖ < 1 / 2 := by simpa using hx
  have hgx : 0 ≤ g x := hpos x (ball_subset_ball (by norm_num) hx)
  have hA := fun (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : |r| < 3 / 8) => A_deriv n m hm g hg x hx0 r hr
  have hIg : ∀ (k : ℕ), 1 ≤ k → ∀ r : ℝ, |r| < 3 / 8 →
      Integrable (fun y => g (x + r • y) * q n k y) := fun k hk r hr =>
    int_mul_q n k hk _ (comp_cont n g hg.continuousOn x r hx0 hr)
  have hIl : ∀ (k : ℕ), 1 ≤ k → ∀ r : ℝ, |r| < 3 / 8 →
      Integrable (fun y => OMA.S_mo_297586.lap g (x + r • y) * q n k y) := fun k hk r hr =>
    int_mul_q n k hk _ (comp_cont n _ (lap_cont n g hg) x r hx0 hr)
  have hAnn : ∀ (k : ℕ), 1 ≤ k → ∀ r : ℝ, |r| < 3 / 8 → 0 ≤ ∫ y, g (x + r • y) * q n k y := by
    intro k hk r hr
    apply integral_nonneg
    intro y
    by_cases hy : ‖y‖ ≤ 1
    · exact mul_nonneg (hpos _ (aff_mem n x y r hx0 hr hy)) (q_nonneg n k y)
    · simp [q_zero_of_le n k hk y (le_of_lt (not_le.1 hy))]
  have hlapint : ∀ (k : ℕ), 1 ≤ k → ∀ r : ℝ, |r| < 3 / 8 →
      l * ∫ y, g (x + r • y) * q n k y ≤ ∫ y, OMA.S_mo_297586.lap g (x + r • y) * q n k y := by
    intro k hk r hr
    rw [← integral_const_mul]
    apply integral_mono ((hIg k hk r hr).const_mul l) (hIl k hk r hr)
    intro y
    by_cases hy : ‖y‖ ≤ 1
    · have h1 := hlap _ (aff_mem n x y r hx0 hr hy)
      have h2 := q_nonneg n k y
      change l * (g (x + r • y) * q n k y) ≤ OMA.S_mo_297586.lap g (x + r • y) * q n k y
      nlinarith
    · simp [q_zero_of_le n k hk y (le_of_lt (not_le.1 hy))]
  have hsub : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) (1 / 4) → |r| < 3 / 8 := by
    intro r hr
    rw [abs_of_nonneg hr.1]
    linarith [hr.2]
  have hsub' : ∀ r : ℝ, r ∈ interior (Set.Icc (0 : ℝ) (1 / 4)) → r ∈ Set.Icc (0 : ℝ) (1 / 4) :=
    fun r hr => interior_subset hr
  -- A 2 is monotone
  have hmono2 : MonotoneOn (fun r => ∫ y, g (x + r • y) * q n 2 y) (Set.Icc (0 : ℝ) (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
    · exact fun r hr => (hA 2 (by norm_num) r (hsub r hr)).continuousAt.continuousWithinAt
    · exact fun r hr =>
        (hA 2 (by norm_num) r (hsub r (hsub' r hr))).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := hsub' r hr
      rw [(hA 2 (by norm_num) r (hsub r hr')).deriv]
      have h1 := hlapint 3 (by norm_num) r (hsub r hr')
      have h2 := hAnn 3 (by norm_num) r (hsub r hr')
      have h3 : 0 ≤ ∫ y, OMA.S_mo_297586.lap g (x + r • y) * q n (2 + 1) y :=
        le_trans (mul_nonneg hl0.le h2) h1
      have h4 : 0 ≤ r / (2 * (((2 : ℕ) : ℝ) + 1)) := div_nonneg hr'.1 (by positivity)
      exact mul_nonneg h4 h3
  have hA20 : (∫ y, g (x + (0 : ℝ) • y) * q n 2 y) = g x * ∫ y, q n 2 y := by
    simp only [zero_smul, add_zero]
    rw [integral_const_mul]
  have hA2 : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) (1 / 4) →
      g x * (∫ y, q n 2 y) ≤ ∫ y, g (x + r • y) * q n 2 y := by
    intro r hr
    have h := hmono2 (Set.left_mem_Icc.2 (by norm_num)) hr hr.1
    simp only [] at h
    rw [hA20] at h
    exact h
  -- the first level
  have hmono1 : MonotoneOn (fun r => (∫ y, g (x + r • y) * q n 1 y) -
      l * (∫ y, q n 2 y) * g x / 8 * r ^ 2) (Set.Icc (0 : ℝ) (1 / 4)) := by
    have hd : ∀ r : ℝ, |r| < 3 / 8 → HasDerivAt (fun r => (∫ y, g (x + r • y) * q n 1 y) -
        l * (∫ y, q n 2 y) * g x / 8 * r ^ 2)
        (r / (2 * (((1 : ℕ) : ℝ) + 1)) * (∫ y, OMA.S_mo_297586.lap g (x + r • y) * q n (1 + 1) y) -
          l * (∫ y, q n 2 y) * g x / 8 * (2 * r)) r := by
      intro r hr
      have h1 := hA 1 le_rfl r hr
      have h2 : HasDerivAt (fun r : ℝ => l * (∫ y, q n 2 y) * g x / 8 * r ^ 2)
          (l * (∫ y, q n 2 y) * g x / 8 * (2 * r)) r := by
        have := (hasDerivAt_pow 2 r).const_mul (l * (∫ y, q n 2 y) * g x / 8)
        simpa using this
      exact h1.sub h2
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
    · exact fun r hr => (hd r (hsub r hr)).continuousAt.continuousWithinAt
    · exact fun r hr => (hd r (hsub r (hsub' r hr))).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := hsub' r hr
      rw [(hd r (hsub r hr')).deriv]
      have h1 := hlapint 2 (by norm_num) r (hsub r hr')
      have h2 := hA2 r hr'
      have h3 : l * (g x * ∫ y, q n 2 y) ≤ ∫ y, OMA.S_mo_297586.lap g (x + r • y) * q n (1 + 1) y :=
        le_trans (mul_le_mul_of_nonneg_left h2 hl0.le) h1
      have hr0 := hr'.1
      push_cast
      nlinarith
  have hstep := hmono1 (Set.left_mem_Icc.2 (by norm_num)) (Set.right_mem_Icc.2 (by norm_num))
    (by norm_num)
  simp only [] at hstep
  have hA10 := hAnn 1 le_rfl 0 (by norm_num)
  -- the bound of A 1 (1/4)
  have hG : Integrable (Set.indicator (ball (0 : E n) 1) (fun z => |g z| ^ 2)) :=
    hint.1.integrable_indicator measurableSet_ball
  have hGc : Integrable (fun y : E n =>
      Set.indicator (ball (0 : E n) 1) (fun z => |g z| ^ 2) (x + ((1 : ℝ) / 4) • y)) :=
    (hG.comp_add_left x).comp_smul (by norm_num : ((1 : ℝ) / 4) ≠ 0)
  have hGv : ∫ y : E n, Set.indicator (ball (0 : E n) 1) (fun z => |g z| ^ 2) (x + ((1 : ℝ) / 4) • y)
      ≤ (((1 : ℝ) / 4) ^ n)⁻¹ := by
    have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure (E n))
      (fun t => Set.indicator (ball (0 : E n) 1) (fun z => |g z| ^ 2) (x + t)) ((1 : ℝ) / 4)
      (hR := by norm_num)
    rw [h1, integral_add_left_eq_self, integral_indicator measurableSet_ball,
      finrank_euclideanSpace_fin, smul_eq_mul]
    calc (((1 : ℝ) / 4) ^ n)⁻¹ * ∫ z in ball (0 : E n) 1, |g z| ^ 2
        ≤ (((1 : ℝ) / 4) ^ n)⁻¹ * 1 := mul_le_mul_of_nonneg_left hint.2 hpn.le
      _ = (((1 : ℝ) / 4) ^ n)⁻¹ := mul_one _
  have hB : (∫ y, g (x + ((1 : ℝ) / 4) • y) * q n 1 y) ≤
      ((∫ y, q n 1 y) + (((1 : ℝ) / 4) ^ n)⁻¹) / 2 := by
    have h1 : (∫ y, g (x + ((1 : ℝ) / 4) • y) * q n 1 y) ≤ ∫ y : E n, (q n 1 y +
        Set.indicator (ball (0 : E n) 1) (fun z => |g z| ^ 2) (x + ((1 : ℝ) / 4) • y)) / 2 := by
      apply integral_mono (hIg 1 le_rfl _ (by norm_num [abs_of_pos])) ((hqi.add hGc).div_const 2)
      intro y
      have hq0 := q_nonneg n 1 y
      have hq1 := q_le_one n 1 y
      by_cases hy : ‖y‖ ≤ 1
      · have hz := aff_mem n x y (1 / 4) hx0 (by norm_num [abs_of_pos]) hy
        change g (x + ((1 : ℝ) / 4) • y) * q n 1 y ≤ (q n 1 y +
          Set.indicator (ball (0 : E n) 1) (fun z => |g z| ^ 2) (x + ((1 : ℝ) / 4) • y)) / 2
        rw [Set.indicator_of_mem hz, sq_abs]
        nlinarith [sq_nonneg (g (x + ((1 : ℝ) / 4) • y) - q n 1 y)]
      · change g (x + ((1 : ℝ) / 4) • y) * q n 1 y ≤ (q n 1 y +
          Set.indicator (ball (0 : E n) 1) (fun z => |g z| ^ 2) (x + ((1 : ℝ) / 4) • y)) / 2
        rw [q_zero_of_le n 1 le_rfl y (le_of_lt (not_le.1 hy)), mul_zero, zero_add]
        have : 0 ≤ Set.indicator (ball (0 : E n) 1) (fun z => |g z| ^ 2) (x + ((1 : ℝ) / 4) • y) :=
          Set.indicator_nonneg (fun z _ => sq_nonneg _) _
        linarith
    refine h1.trans ?_
    rw [integral_div, integral_add hqi hGc]
    linarith
  rw [le_div_iff₀ hl0, le_div_iff₀ hc2]
  norm_num at hstep hA10
  nlinarith [hstep, hA10, hB]


end OMA.P_mo_297586

open MeasureTheory Metric Filter in
open scoped ContDiff Topology in
theorem OMA.solution : type_of% @OMA.S_mo_297586.main := by
  intro n f hsm hpos hint hlap
  obtain ⟨C0, hC0, hkey⟩ := OMA.P_mo_297586.key n
  have hlim : Tendsto (fun l : ℝ => C0 / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with l
    apply Real.sSup_nonneg
    rintro y ⟨x, _, rfl⟩
    exact abs_nonneg _
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with l hl
    have hl0 : 0 < l := by linarith
    apply Real.sSup_le
    · rintro y ⟨x, hx, rfl⟩
      have hx1 : x ∈ ball (0 : OMA.S_mo_297586.Space n) 1 :=
        ball_subset_ball (by norm_num) hx
      change |f l x| ≤ C0 / l
      rw [abs_of_nonneg (hpos l hl0 x hx1)]
      exact hkey (f l) l hl (hsm l hl0) (hpos l hl0) (hint l hl0) (hlap l hl0) x hx
    · positivity

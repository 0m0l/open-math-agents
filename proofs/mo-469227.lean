import OMAStatements.S_mo_469227
import Mathlib

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OMA.P_mo_469227

noncomputable def factor (c a b w : ℂ) : ℂ :=
  ((w - b) * (c - a)) / ((w - a) * (c - b))

lemma factor_sub_one {c a b w : ℂ} (ha : w ≠ a) (hb : c ≠ b) :
    factor c a b w - 1 = ((w - c) * (b - a)) / ((w - a) * (c - b)) := by
  unfold factor
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr hb]
  ring

lemma norm_factor_sub_one_far {c a b w : ℂ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (hw : ‖w‖ ≤ R)
    (hca : 2 * (‖c‖ + M) ≤ ‖a‖) (hwa : 2 * R ≤ ‖a‖)
    (hp : ‖b - a‖ ≤ M) :
    ‖factor c a b w - 1‖ ≤ (4 * (R + ‖c‖) * M) / ‖a‖ ^ 2 := by
  have ha : 0 < ‖a‖ := by linarith
  have hwa' : ‖a‖ / 2 ≤ ‖w - a‖ := by
    have := norm_add_le (a - w) w
    rw [sub_add_cancel, norm_sub_rev] at this
    linarith
  have hba : ‖a‖ ≤ ‖b‖ + M := by
    have := norm_add_le (a - b) b
    rw [sub_add_cancel, norm_sub_rev] at this
    linarith
  have hcb : ‖a‖ / 2 ≤ ‖c - b‖ := by
    have := norm_add_le (b - c) c
    rw [sub_add_cancel, norm_sub_rev] at this
    linarith
  have hwa₀ : w ≠ a := by
    intro h
    simp [h] at hwa'
    linarith
  have hcb₀ : c ≠ b := by
    intro h
    simp [h] at hcb
    linarith
  rw [factor_sub_one hwa₀ hcb₀, norm_div, norm_mul, norm_mul]
  have hnum : ‖w - c‖ * ‖b - a‖ ≤ (R + ‖c‖) * M :=
    mul_le_mul ((norm_sub_le _ _).trans (add_le_add_left hw _)) hp
      (norm_nonneg _) (by positivity)
  have hden : ‖a‖ ^ 2 / 4 ≤ ‖w - a‖ * ‖c - b‖ := by
    calc
      ‖a‖ ^ 2 / 4 = (‖a‖ / 2) * (‖a‖ / 2) := by ring
      _ ≤ _ := mul_le_mul hwa' hcb (by positivity) (norm_nonneg _)
  have hleft : 0 < ‖a‖ ^ 2 / 4 := by positivity
  calc
    ‖w - c‖ * ‖b - a‖ / (‖w - a‖ * ‖c - b‖) ≤
        ((R + ‖c‖) * M) / (‖a‖ ^ 2 / 4) :=
      div_le_div₀ (by positivity) hnum hleft hden
    _ = _ := by ring

noncomputable def multiplicity (F : ℂ → ℂ) (u : ℂ) : ℕ :=
  (analyticOrderAt F u).toNat

lemma order_ne_top {F : ℂ → ℂ} {c : ℂ} (hF : Differentiable ℂ F) (hc : F c ≠ 0)
    (u : ℂ) : analyticOrderAt F u ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ F univ := fun w _ => hF.analyticAt w
  exact ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
    (mem_univ u) (by rw [(hF.analyticAt c).analyticOrderAt_eq_zero.mpr hc]; simp)

lemma divisor_eq_multiplicity {F : ℂ → ℂ} {c : ℂ} (hF : Differentiable ℂ F)
    (hc : F c ≠ 0) {U : Set ℂ} {u : ℂ} (hu : u ∈ U) :
    MeromorphicOn.divisor F U u = (multiplicity F u : ℤ) := by
  have ha : AnalyticOnNhd ℂ F U := fun w _ => hF.analyticAt w
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha hu, ← ENat.natCast_toNat (order_ne_top hF hc u)]
  simp [multiplicity]

lemma circle_log_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) {C A R : ℝ} {c : ℂ}
    (hC : 0 < C) (hA : 0 ≤ A) (hR : 0 ≤ R) (h : ∀ w, ‖F w‖ ≤ C * Real.exp (A * ‖w‖)) :
    Real.circleAverage (fun w => Real.log ‖F w‖) c R ≤
      max (Real.log C) 0 + A * (R + ‖c‖) := by
  have hm : MeromorphicOn F (Metric.sphere c |R|) := fun w _ => (hF.analyticAt w).meromorphicAt
  apply Real.circleAverage_mono_on_of_le_circle hm.circleIntegrable_log_norm
  intro w hw
  have hdist : ‖w - c‖ = R := by
    simpa [abs_of_nonneg hR, dist_eq_norm] using Metric.mem_sphere.mp hw
  have hnorm : ‖w‖ ≤ R + ‖c‖ := by
    simpa [hdist] using norm_add_le (w - c) c
  by_cases hw' : F w = 0
  · simp only [hw', norm_zero, Real.log_zero]
    positivity
  calc
    Real.log ‖F w‖ ≤ Real.log (C * Real.exp (A * ‖w‖)) :=
      Real.log_le_log (norm_pos_iff.mpr hw') (h w)
    _ = Real.log C + A * ‖w‖ := by
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ _ := add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left hnorm hA)

lemma jensen_count {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hc : F c ≠ 0)
    {r : ℝ} (hr : 0 < r) (s : Finset ℂ) (hs : ∀ u ∈ s, ‖u - c‖ ≤ r) :
    Real.log 2 * ∑ u ∈ s, (multiplicity F u : ℝ) ≤
      Real.circleAverage (fun u => Real.log ‖F u‖) c (2 * r) - Real.log ‖F c‖ := by
  classical
  let R : ℝ := 2 * r
  have hR : 0 < R := by dsimp [R]; positivity
  let U := Metric.closedBall c |R|
  let D := MeromorphicOn.divisor F U
  have han : AnalyticOnNhd ℂ F U := fun w _ => hF.analyticAt w
  have hmer : MeromorphicOn F U := fun w hw => (han w hw).meromorphicAt
  have hcenter : c ∈ U := by simp [U]
  have hDc : D c = 0 := by
    rw [show D c = MeromorphicOn.divisor F U c from rfl,
      MeromorphicOn.AnalyticOnNhd.divisor_apply han hcenter,
      (hF.analyticAt c).analyticOrderAt_eq_zero.mpr hc]
    simp
  change _ ≤ Real.circleAverage (fun u => Real.log ‖F u‖) c R - _
  rw [hmer.circleAverage_log_norm hR.ne']
  change _ ≤ (∑ᶠ u, (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹)) +
    (D c : ℝ) * Real.log R + Real.log ‖meromorphicTrailingCoeffAt F c‖ - _
  rw [hDc, Int.cast_zero, zero_mul, add_zero,
    (hF.analyticAt c).meromorphicTrailingCoeffAt_of_ne_zero hc, add_sub_cancel_right]
  let g : ℂ → ℝ := fun u => (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹)
  change _ ≤ ∑ᶠ u, g u
  have hn : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hz : D u = 0
    · simp [g, hz]
    have hu : u ∈ U := D.supportWithinDomain hz
    have hu' : ‖c - u‖ ≤ R := by
      simpa only [abs_of_pos hR, norm_sub_rev c u] using mem_closedBall_iff_norm.mp hu
    have hne : c ≠ u := fun h => hz (h ▸ hDc)
    have hpos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hd : 0 ≤ (D u : ℝ) := by
      change 0 ≤ (MeromorphicOn.divisor F U u : ℝ)
      rw [divisor_eq_multiplicity hF hc hu]
      positivity
    apply mul_nonneg hd (Real.log_nonneg _)
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hpos).mpr (by simpa using hu')
  let t := (D.finiteSupport (isCompact_closedBall c |R|)).toFinset
  have ht : Function.support g ⊆ ↑(s ∪ t) := by
    intro u hu
    have hz : D u ≠ 0 := by
      intro hz
      exact hu (by simp [g, hz])
    have hus : u ∈ t := by simpa [t] using hz
    exact Finset.mem_union.mpr (Or.inr hus)
  rw [finsum_eq_sum_of_support_subset g ht, Finset.mul_sum]
  calc
    ∑ u ∈ s, Real.log 2 * (multiplicity F u : ℝ) ≤ ∑ u ∈ s, g u := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases he : c = u
      · subst u
        simp [g, hDc, multiplicity, (hF.analyticAt c).analyticOrderAt_eq_zero.mpr hc]
      have hpos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hul : ‖c - u‖ ≤ r := by simpa only [norm_sub_rev c u] using hs u hu
      have hub : u ∈ U := by
        apply mem_closedBall_iff_norm.mpr
        rw [abs_of_pos hR, norm_sub_rev u c]
        dsimp [R]
        linarith
      have hd : (D u : ℝ) = (multiplicity F u : ℝ) := by
        change (MeromorphicOn.divisor F U u : ℝ) = _
        rw [divisor_eq_multiplicity hF hc hub, Int.cast_natCast]
      have hl : Real.log 2 ≤ Real.log (R * ‖c - u‖⁻¹) := by
        apply Real.log_le_log (by norm_num)
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hpos).mpr (by dsimp [R]; linarith)
      rw [show g u = (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹) from rfl, hd, mul_comm (Real.log 2)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun i _ _ => hn i)

lemma count_linear {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} (hc : F c ≠ 0)
    {C A : ℝ} (hC : 0 < C) (hA : 0 ≤ A) (h : ∀ w, ‖F w‖ ≤ C * Real.exp (A * ‖w‖)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℂ) (r : ℝ), 1 ≤ r →
      (∀ u ∈ s, ‖u‖ ≤ r) → ∑ u ∈ s, (multiplicity F u : ℝ) ≤ K * r := by
  let L : ℝ := max (Real.log C) 0 + A * (3 * ‖c‖) + |Real.log ‖F c‖| + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 * A + L) / Real.log 2, by dsimp [L]; positivity, ?_⟩
  intro s r hr hs
  have hr' : 0 < r + ‖c‖ := by
    have := norm_nonneg c
    linarith
  have hj := jensen_count hF hc hr' s (fun u hu => (norm_sub_le _ _).trans
    (add_le_add_left (hs u hu) _))
  have hg := circle_log_bound hF hC hA (by positivity : 0 ≤ 2 * (r + ‖c‖)) h
      (c := c)
  have he : Real.log 2 * ∑ u ∈ s, (multiplicity F u : ℝ) ≤ 2 * A * r + L := by
    dsimp [L]
    linarith [neg_abs_le (Real.log ‖F c‖)]
  have he' : (∑ u ∈ s, (multiplicity F u : ℝ)) * Real.log 2 ≤ (2 * A + L) * r := by
    have := mul_le_mul_of_nonneg_left hr hL
    linarith
  simpa only [div_mul_eq_mul_div] using (le_div_iff₀ hlog).mpr he'

lemma summable_weight {a : ℕ → ℂ} {m : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ i, 0 ≤ m i)
    (hcount : ∀ (s : Finset ℕ) (r : ℝ), 1 ≤ r →
      (∀ i ∈ s, ‖a i‖ ≤ r) → ∑ i ∈ s, m i ≤ K * r) :
    Summable fun i => m i / (max 1 ‖a i‖ * Real.sqrt (max 1 ‖a i‖)) := by
  classical
  let q : ℕ → ℝ := fun i => max 1 ‖a i‖
  have hq : ∀ i, 1 ≤ q i := fun i => le_max_left _ _
  have hx (i : ℕ) : ∃ n : ℕ, q i ≤ (4 : ℝ) ^ (n + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (q i) (by norm_num : (1 : ℝ) < 4)
    refine ⟨n, hn.le.trans ?_⟩
    rw [pow_succ]
    have : 0 ≤ (4 : ℝ)^n := by positivity
    linarith
  let level : ℕ → ℕ := fun i => Nat.find (hx i)
  have hlo (i : ℕ) : (4 : ℝ) ^ level i ≤ q i := by
    generalize he : level i = n
    cases n with
    | zero => simpa using hq i
    | succ k =>
      have h := Nat.find_min (hx i) (show k < Nat.find (hx i) from
        by change k < level i; omega)
      exact le_of_lt (lt_of_not_ge h)
  let f : ℕ → ℝ := fun i => m i / (q i * Real.sqrt (q i))
  have hf (i : ℕ) : 0 ≤ f i := by
    dsimp [f]
    exact div_nonneg (hm i) (by
      have := hq i
      positivity)
  have hgeom : Summable (fun n : ℕ => (4 * K) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  apply summable_of_sum_le hf (c := ∑' n : ℕ, (4 * K) * (1 / 2 : ℝ) ^ n)
  intro s
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image level) (g := level) (fun i hi => Finset.mem_image_of_mem level hi) f]
  calc
    _ ≤ ∑ j ∈ s.image level, (4 * K) * (1 / 2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      let S := s.filter (fun i => level i = j)
      have hd : (0 : ℝ) < 8 ^ j := by positivity
      have hS (i : ℕ) (hi : i ∈ S) : level i = j := (Finset.mem_filter.mp hi).2
      have hu : ∑ i ∈ S, m i ≤ K * (4 : ℝ) ^ (j + 1) := by
        apply hcount S _ (one_le_pow₀ (by norm_num))
        intro i hi
        have := Nat.find_spec (hx i)
        change q i ≤ (4 : ℝ) ^ (level i + 1) at this
        rw [hS i hi] at this
        exact (le_max_right _ _).trans this
      have hprod (i : ℕ) (hi : i ∈ S) : (8 : ℝ) ^ j ≤ q i * Real.sqrt (q i) := by
        have H := hlo i
        rw [hS i hi] at H
        have hsq : (2 : ℝ) ^ j ≤ Real.sqrt (q i) := by
          apply (Real.le_sqrt (by positivity) (le_trans zero_le_one (hq i))).mpr
          convert H using 1
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
        exact mul_le_mul H hsq (by positivity) (le_trans zero_le_one (hq i))
      change ∑ i ∈ S, f i ≤ _
      calc
        _ ≤ ∑ i ∈ S, m i / (8 : ℝ) ^ j := by
          exact Finset.sum_le_sum (fun i hi =>
            div_le_div_of_nonneg_left (hm i) hd (hprod i hi))
        _ ≤ K * (4 : ℝ) ^ (j + 1) / (8 : ℝ) ^ j := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right hu hd.le
        _ = _ := by
          rw [pow_succ, show (1 / 2 : ℝ) = 4 / 8 by norm_num, div_pow]
          ring
    _ ≤ _ := hgeom.sum_le_tsum _ (fun j _ => by positivity)

lemma slit_of_near_one {u : ℂ} (h : ‖u - 1‖ ≤ 1 / 2) : u ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have H := Complex.abs_re_le_norm (u - 1)
  simp only [Complex.sub_re, Complex.one_re] at H
  linarith [neg_abs_le (u.re - 1)]

lemma norm_log_near_one {u : ℂ} (hu : ‖u - 1‖ ≤ 1 / 2) :
    ‖Complex.log u‖ ≤ 2 * ‖u - 1‖ := by
  let S := Metric.closedBall (1 : ℂ) (1 / 2)
  have hs : ∀ x ∈ S, ‖x - 1‖ ≤ 1 / 2 := fun _ hx => mem_closedBall_iff_norm.mp hx
  have hdiff : ∀ x ∈ S, DifferentiableAt ℂ Complex.log x := fun x hx =>
    Complex.differentiableAt_log (slit_of_near_one (hs x hx))
  have hbound : ∀ x ∈ S, ‖deriv Complex.log x‖ ≤ 2 := by
    intro x hx
    rw [(Complex.hasDerivAt_log (slit_of_near_one (hs x hx))).deriv, norm_inv]
    have h := norm_add_le (1 - x) x
    rw [sub_add_cancel, norm_one, norm_sub_rev] at h
    have hpos : 0 < ‖x‖ := by linarith [hs x hx]
    rw [← one_div, div_le_iff₀ hpos]
    linarith [hs x hx]
  simpa only [Complex.log_one, sub_zero] using
    Convex.norm_image_sub_le_of_norm_deriv_le (x := (1 : ℂ)) hdiff hbound (convex_closedBall _ _)
      (by simp [S]) (mem_closedBall_iff_norm.mpr hu)

lemma extend_germ (f : ℂ → ℂ)
    (h : ∀ x, ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[𝓝[≠] x] g) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ x g, AnalyticAt ℂ g x → f =ᶠ[𝓝[≠] x] g → G x = g x := by
  let G := fun x => (𝓝[≠] x).limUnder f
  have hv (x : ℂ) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g x) (hfg : f =ᶠ[𝓝[≠] x] g) :
      G x = g x :=
    ((tendsto_nhdsWithin_of_tendsto_nhds hg.continuousAt).congr' hfg.symm).limUnder_eq
  refine ⟨G, ?_, hv⟩
  intro x
  obtain ⟨g, hg, hfg⟩ := h x
  apply hg.differentiableAt.congr_of_eventuallyEq
  have H : ∀ᶠ y in 𝓝 x, y ≠ x → f y = g y := by simpa using eventually_nhdsWithin_iff.mp hfg
  filter_upwards [H.eventually_nhds, hg.eventually_analyticAt] with y Hy hgy
  by_cases hy : y = x
  · subst y
    exact hv x g hg hfg
  apply hv y g hgy
  have H' : ∀ᶠ w in 𝓝 y, w ≠ x := eventually_ne_nhds hy
  apply Filter.EventuallyEq.filter_mono _ nhdsWithin_le_nhds
  filter_upwards [Hy, H'] with w hw hw'
  exact hw hw'

lemma analytic_factor {c a b w : ℂ} (ha : w ≠ a) (hc : c ≠ b) :
    AnalyticAt ℂ (factor c a b) w := by
  unfold factor
  exact ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).div
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)
    (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hc))

noncomputable def logTerm (c : ℂ) (a b : ℕ → ℂ) (m : ℕ → ℕ)
    (n : ℕ) (w : ℂ) : ℂ := (m n : ℂ) * Complex.log (factor c (a n) (b n) w)

noncomputable def logTail (c : ℂ) (a b : ℕ → ℂ) (m : ℕ → ℕ)
    (N : ℕ) (w : ℂ) : ℂ := ∑' n : ℕ, logTerm c a b m (n + N) w

lemma tail_analytic {a b : ℕ → ℂ} {m : ℕ → ℕ} {c : ℂ} {M R : ℝ} (hR : 0 < R)
    (hc : ∀ n, c ≠ b n) (hM : 0 ≤ M) (hp : ∀ n, ‖b n - a n‖ ≤ M)
    (ha : ∀ T : ℝ, ∃ N : ℕ, ∀ n ≥ N, T < ‖a n‖)
    (hs : Summable fun i => (m i : ℝ) / (max 1 ‖a i‖ * Real.sqrt (max 1 ‖a i‖))) :
    ∃ N : ℕ, (∀ n ≥ N, R < ‖a n‖ ∧ R < ‖b n‖) ∧
      AnalyticOnNhd ℂ (logTail c a b m N) (Metric.ball 0 R) ∧
      ∀ w ∈ Metric.ball 0 R, Summable (fun n => logTerm c a b m n w) := by
  let B : ℝ := 4 * (R + ‖c‖) * M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨N, hN⟩ := ha (max (2 * (‖c‖ + M)) (max (2 * R + M + 1) (2 * B + 1)))
  have hb (n : ℕ) (hn : N ≤ n) : R < ‖a n‖ ∧ R < ‖b n‖ := by
    have H := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hN n hn))
    have hdiff := norm_add_le (a n - b n) (b n)
    rw [sub_add_cancel, norm_sub_rev] at hdiff
    have := hp n
    constructor <;> linarith
  have hf (n : ℕ) (hn : N ≤ n) (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      ‖factor c (a n) (b n) w - 1‖ ≤ B / ‖a n‖ ^ 2 := by
    have hw' : ‖w‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hT := hN n hn
    have ha' : 2 * R + M + 1 < ‖a n‖ :=
      (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hT)
    exact norm_factor_sub_one_far hM hR hw'.le
      ((le_max_left _ _).trans hT.le) (by linarith) (hp n)
  have hlo (n : ℕ) (hn : N ≤ n) : 2 * B + 1 < ‖a n‖ :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hN n hn))
  have hnear (n : ℕ) (hn : N ≤ n) (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      ‖factor c (a n) (b n) w - 1‖ ≤ 1 / 2 := by
    refine (hf n hn w hw).trans ?_
    have hA := hlo n hn
    have hpos : 0 < ‖a n‖ := by linarith
    rw [div_le_iff₀ (by positivity : 0 < ‖a n‖ ^ 2)]
    nlinarith [mul_nonneg (show 0 ≤ ‖a n‖ by positivity)
      (show 0 ≤ ‖a n‖ - 1 by linarith)]
  let d : ℕ → ℝ := fun i =>
    (2 * B) * ((m i : ℝ) / (max 1 ‖a i‖ * Real.sqrt (max 1 ‖a i‖)))
  have hd : Summable (fun n => d (n + N)) :=
    (summable_nat_add_iff N).mpr (hs.mul_left (2 * B))
  have hd' (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      ‖logTerm c a b m (n + N) w‖ ≤ d (n + N) := by
    let i := n + N
    have hi : N ≤ i := by dsimp [i]; omega
    have hA : 1 ≤ ‖a i‖ := by linarith [hlo i hi]
    have hnum := (norm_log_near_one (hnear i hi w hw)).trans
      (mul_le_mul_of_nonneg_left (hf i hi w hw) (by norm_num : (0 : ℝ) ≤ 2))
    unfold d logTerm
    rw [norm_mul, Complex.norm_natCast, max_eq_right hA]
    have hsq : Real.sqrt ‖a i‖ ≤ ‖a i‖ := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg (show 0 ≤ ‖a i‖ by positivity) (sub_nonneg.mpr hA)]
    have hden : 0 < ‖a i‖ * Real.sqrt ‖a i‖ := by positivity
    calc
      (m i : ℝ) * ‖Complex.log (factor c (a i) (b i) w)‖ ≤
        (m i : ℝ) * (2 * (B / ‖a i‖ ^ 2)) := by gcongr
      _ = (2 * B * (m i : ℝ)) / ‖a i‖ ^ 2 := by ring
      _ ≤ (2 * B * (m i : ℝ)) / (‖a i‖ * Real.sqrt ‖a i‖) :=
        div_le_div_of_nonneg_left (by positivity) hden (by rw [pow_two]; gcongr)
      _ = _ := by ring
  have hterm (n : ℕ) : DifferentiableOn ℂ (logTerm c a b m (n + N)) (Metric.ball 0 R) := by
    intro w hw
    have hi : N ≤ n + N := by omega
    have hw' : ‖w‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hne : w ≠ a (n + N) := by
      intro he
      rw [he] at hw'
      linarith [(hb (n + N) hi).1]
    have H := (Complex.differentiableAt_log (slit_of_near_one (hnear _ hi w hw))).comp w
      (analytic_factor hne (hc (n + N))).differentiableAt
    have hh : DifferentiableAt ℂ (fun _ : ℂ => (m (n + N) : ℂ)) w :=
      differentiableAt_const _
    exact (hh.mul H).differentiableWithinAt
  have htail : DifferentiableOn ℂ (logTail c a b m N) (Metric.ball 0 R) := by
    apply (tendstoUniformlyOn_tsum_nat hd hd').tendstoLocallyUniformlyOn.differentiableOn
      _ Metric.isOpen_ball
    exact Eventually.of_forall (fun k => DifferentiableOn.fun_sum (fun n _ => hterm n))
  exact ⟨N, hb, htail.analyticOnNhd Metric.isOpen_ball, fun w hw =>
    (summable_nat_add_iff N).mp (hd.of_norm_bounded (fun n => hd' n w hw))⟩

lemma factor_ne_zero {c a b w : ℂ} (ha : w ≠ a) (hb : w ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) : factor c a b w ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hca))
    (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hcb))

noncomputable def replacedRaw (F : ℂ → ℂ) (c : ℂ) (a b : ℕ → ℂ) (m : ℕ → ℕ)
    (w : ℂ) : ℂ :=
  open Classical in
  if w ∈ range b then 0 else F w * Complex.exp (∑' n, logTerm c a b m n w)

lemma replacedRaw_eq {F : ℂ → ℂ} {c w : ℂ} {a b : ℕ → ℂ} {m : ℕ → ℕ} {N : ℕ}
    (hca : ∀ n, c ≠ a n) (hcb : ∀ n, c ≠ b n) (hm : ∀ n, 0 < m n)
    (haw : ∀ n < N, w ≠ a n) (hbw : ∀ n ≥ N, w ≠ b n)
    (hs : Summable (fun n => logTerm c a b m n w)) :
    replacedRaw F c a b m w = F w *
      (∏ i ∈ Finset.range N, factor c (a i) (b i) w ^ m i) *
      Complex.exp (logTail c a b m N w) := by
  classical
  by_cases hw : w ∈ range b
  · rw [replacedRaw, if_pos hw]
    obtain ⟨k, hk⟩ := hw
    have hk' : k < N := by
      by_contra! h
      exact hbw k h hk.symm
    have hz : factor c (a k) (b k) w ^ m k = 0 := by
      simp [factor, ← hk, (hm k).ne']
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hk') hz, mul_zero, zero_mul]
  · rw [replacedRaw, if_neg hw, ← hs.sum_add_tsum_nat_add N, Complex.exp_add, Complex.exp_sum,
      mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    have hbk : w ≠ b k := fun he => hw ⟨k, he.symm⟩
    rw [logTerm, Complex.exp_nat_mul, Complex.exp_log
      (factor_ne_zero (haw k (Finset.mem_range.mp hk)) hbk (hca k) (hcb k))]

lemma analytic_head {c x : ℂ} {a b : ℕ → ℂ} {m : ℕ → ℕ} {s : Finset ℕ}
    (hca : ∀ n ∈ s, x ≠ a n) (hcb : ∀ n, c ≠ b n) :
    AnalyticAt ℂ (fun w => ∏ i ∈ s, factor c (a i) (b i) w ^ m i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) x)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((analytic_factor (hca i (Finset.mem_insert_self _ _)) (hcb i)).pow _).mul
      (ih (fun j hj => hca j (Finset.mem_insert_of_mem hj)))

lemma head_ne_zero {c x : ℂ} {a b : ℕ → ℂ} {m : ℕ → ℕ} {s : Finset ℕ}
    (hca : ∀ n, c ≠ a n) (hcb : ∀ n, c ≠ b n) (hm : ∀ n, 0 < m n)
    (hx : ∀ n ∈ s, x ≠ a n) :
    (∏ i ∈ s, factor c (a i) (b i) x ^ m i) ≠ 0 ↔
      ∀ n ∈ s, x ≠ b n := by
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h n hn he
    exact h n hn (by simp [factor, he, (hm n).ne'])
  · exact fun h n hn => pow_ne_zero _ (factor_ne_zero (hx n hn) (h n hn) (hca n) (hcb n))

lemma finite_cancel {c x w : ℂ} {F H : ℂ → ℂ} {a b : ℕ → ℂ} {m : ℕ → ℕ}
    {N k : ℕ} (hk : k < N) (hx : a k = x) (hw : w ≠ x)
    (hc : c ≠ b k) (hFH : F w = (w - x) ^ m k * H w) :
    F w * (∏ i ∈ Finset.range N, factor c (a i) (b i) w ^ m i) =
      H w * (((w - b k) * (c - x) / (c - b k)) ^ m k) *
        (∏ i ∈ (Finset.range N).erase k, factor c (a i) (b i) w ^ m i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hk), hFH]
  have h0 : (w - x) * factor c (a k) (b k) w =
      (w - b k) * (c - x) / (c - b k) := by
    rw [factor, hx]
    field_simp [sub_ne_zero.mpr hw, sub_ne_zero.mpr hc]
  rw [← h0, mul_pow]
  ring

lemma finite_near_source {a : ℕ → ℂ} {x : ℂ} {s : Finset ℕ} (h : ∀ i ∈ s, x ≠ a i) :
    ∀ᶠ w in 𝓝 x, ∀ i ∈ s, w ≠ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have H₁ := eventually_ne_nhds (h i (Finset.mem_insert_self _ _))
    have H₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    filter_upwards [H₁, H₂] with w hw hw'
    simpa only [Finset.forall_mem_insert] using And.intro hw hw'

lemma entire_replace {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a b : ℕ → ℂ} {m : ℕ → ℕ} {c : ℂ} {M : ℝ}
    (hca : ∀ n, c ≠ a n) (hcb : ∀ n, c ≠ b n) (hM : 0 ≤ M)
    (hp : ∀ n, ‖b n - a n‖ ≤ M) (hinj : Function.Injective a)
    (ha : ∀ T : ℝ, ∃ N : ℕ, ∀ n ≥ N, T < ‖a n‖)
    (hm : ∀ n, 0 < m n) (hz : ∀ x, F x = 0 ↔ x ∈ range a)
    (hdecomp : ∀ k, ∃ H, AnalyticAt ℂ H (a k) ∧ H (a k) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (a k), F w = (w - a k) ^ m k * H w)
    (hs : Summable fun i => (m i : ℝ) / (max 1 ‖a i‖ * Real.sqrt (max 1 ‖a i‖))) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ x, G x = 0 ↔ x ∈ range b) ∧
      ∀ x, x ∉ range a → G x = replacedRaw F c a b m x := by
  classical
  let f := replacedRaw F c a b m
  have H (x : ℂ) : ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[𝓝[≠] x] g ∧
      (g x = 0 ↔ x ∈ range b) ∧ (x ∉ range a → g x = f x) := by
    let R : ℝ := ‖x‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨N, hN, han, hsum⟩ := tail_analytic hR hcb hM hp ha hs
    have hRx : x ∈ Metric.ball 0 R := by simp [Metric.mem_ball, dist_eq_norm, R]
    have hRw : ∀ᶠ w in 𝓝 x, w ∈ Metric.ball 0 R := Metric.isOpen_ball.mem_nhds hRx
    have hnorm (w : ℂ) (hw : w ∈ Metric.ball 0 R) : ‖w‖ < R := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hbt (w : ℂ) (hw : w ∈ Metric.ball 0 R) (n : ℕ) (hn : N ≤ n) : w ≠ b n := by
      intro he
      have hh := hnorm w hw
      rw [he] at hh
      linarith [(hN n hn).2]
    have hanE : AnalyticAt ℂ (fun w => Complex.exp (logTail c a b m N w)) x :=
      (Complex.differentiable_exp.analyticAt _).comp (han x hRx)
    by_cases hxa : x ∈ range a
    · obtain ⟨k, hk⟩ := hxa
      have hkN : k < N := by
        by_contra! hh
        have := (hN k hh).1
        rw [hk] at this
        linarith [hnorm x hRx]
      obtain ⟨P, hP, hP0, hPF⟩ := hdecomp k
      rw [hk] at hP hP0 hPF
      have has (n : ℕ) (hn : n ∈ (Finset.range N).erase k) : x ≠ a n := by
        intro he
        exact (Finset.mem_erase.mp hn).1 (hinj (he.symm.trans hk.symm))
      let g := fun w => P w * (((w - b k) * (c - x) / (c - b k)) ^ m k) *
        (∏ i ∈ (Finset.range N).erase k, factor c (a i) (b i) w ^ m i) *
        Complex.exp (logTail c a b m N w)
      have hB : AnalyticAt ℂ (fun w => (((w - b k) * (c - x) / (c - b k)) ^ m k)) x := by
        fun_prop (disch := exact sub_ne_zero.mpr (hcb k))
      refine ⟨g, ((hP.mul hB).mul (analytic_head has hcb)).mul hanE, ?_, ?_, ?_⟩
      · have hsmall := finite_near_source has
        have hne : ∀ᶠ w in 𝓝[≠] x, w ≠ x := by
          exact self_mem_nhdsWithin
        filter_upwards [hRw.filter_mono nhdsWithin_le_nhds, hne,
          hsmall.filter_mono nhdsWithin_le_nhds, hPF.filter_mono nhdsWithin_le_nhds]
          with w hw hwx hws hFw
        have hn (n : ℕ) (hn' : n < N) : w ≠ a n := by
          by_cases e : n = k
          · simpa [e, hk] using hwx
          exact hws n (Finset.mem_erase.mpr ⟨e, Finset.mem_range.mpr hn'⟩)
        change replacedRaw F c a b m w = g w
        rw [replacedRaw_eq hca hcb hm hn (hbt w hw) (hsum w hw),
          finite_cancel hkN hk hwx (hcb k) hFw]
      · have hcx : c - x ≠ 0 := sub_ne_zero.mpr (hk ▸ hca k)
        have hprod := head_ne_zero (m := m) hca hcb hm has
        have hmid : (((x - b k) * (c - x) / (c - b k)) ^ m k) ≠ 0 ↔
            x ≠ b k := by
          simp [pow_ne_zero_iff (hm k).ne', hcx,
            sub_ne_zero.mpr (hcb k), sub_ne_zero]
        have hnz : g x ≠ 0 ↔ x ∉ range b := by
          constructor
          · intro h
            have hh := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1)
            have h₁ := hmid.mp (mul_ne_zero_iff.mp hh.1).2
            have h₂ := hprod.mp hh.2
            rintro ⟨n, hn⟩
            by_cases hnk : n = k
            · subst n
              exact h₁ hn.symm
            by_cases hnN : n < N
            · exact h₂ n (Finset.mem_erase.mpr ⟨hnk, Finset.mem_range.mpr hnN⟩) hn.symm
            exact hbt x hRx n (by omega) hn.symm
          · intro h
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP0 (hmid.mpr
              (fun e => h ⟨k, e.symm⟩))) (hprod.mpr (fun n _ e => h ⟨n, e.symm⟩)))
              (Complex.exp_ne_zero _)
        exact not_iff_not.mp hnz
      · exact fun hh => (hh ⟨k, hk⟩).elim
    · have hna (n : ℕ) (hn : n ∈ Finset.range N) : x ≠ a n :=
        fun e => hxa ⟨n, e.symm⟩
      let g := fun w => F w * (∏ i ∈ Finset.range N, factor c (a i) (b i) w ^ m i) *
        Complex.exp (logTail c a b m N w)
      refine ⟨g, ((hF.analyticAt x).mul (analytic_head hna hcb)).mul hanE, ?_, ?_, ?_⟩
      · filter_upwards [hRw.filter_mono nhdsWithin_le_nhds,
          (finite_near_source hna).filter_mono nhdsWithin_le_nhds] with w hw hwa
        exact replacedRaw_eq hca hcb hm (fun n h => hwa n (Finset.mem_range.mpr h))
          (hbt w hw) (hsum w hw)
      · have hprod := head_ne_zero (m := m) hca hcb hm hna
        have ht : g x ≠ 0 ↔ x ∉ range b := by
          constructor
          · intro h
            have hne := hprod.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2
            rintro ⟨n, hn⟩
            by_cases hnN : n < N
            · exact hne n (Finset.mem_range.mpr hnN) hn.symm
            exact hbt x hRx n (by omega) hn.symm
          · intro h
            exact mul_ne_zero (mul_ne_zero (fun e => hxa ((hz x).mp e))
              (hprod.mpr (fun n _ e => h ⟨n, e.symm⟩))) (Complex.exp_ne_zero _)
        exact not_iff_not.mp ht
      · intro _
        symm
        exact replacedRaw_eq hca hcb hm (fun n h => hna n (Finset.mem_range.mpr h))
          (hbt x hRx) (hsum x hRx)
  obtain ⟨G, hG, hG'⟩ := extend_germ f (fun x => by
    obtain ⟨g, hg, he, _, _⟩ := H x
    exact ⟨g, hg, he⟩)
  refine ⟨G, hG, ?_, ?_⟩
  · intro x
    obtain ⟨g, hg, he, hx, _⟩ := H x
    rw [hG' x g hg he, hx]
  · intro x hx
    obtain ⟨g, hg, he, _, hg'⟩ := H x
    exact (hG' x g hg he).trans (hg' hx)

lemma uniform_normalization {a b : ℕ → ℂ} {c : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ n, c ≠ b n) (hp : ∀ n, ‖b n - a n‖ ≤ M)
    (ha : ∀ T : ℝ, ∃ N : ℕ, ∀ n ≥ N, T < ‖a n‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, max 1 ‖a n‖ ≤ D * ‖c - b n‖ := by
  obtain ⟨N, hN⟩ := ha (2 * (‖c‖ + M) + 1)
  let d : ℕ → ℝ := fun n => max 1 ‖a n‖ / ‖c - b n‖
  let D : ℝ := 2 + ∑ n ∈ Finset.range N, d n
  have hd : ∀ n, 0 ≤ d n := by
    intro n
    dsimp [d]
    positivity
  have hD : 2 ≤ D := by
    dsimp [D]
    linarith [Finset.sum_nonneg (s := Finset.range N) (fun n _ => hd n)]
  refine ⟨D, by linarith, fun n => ?_⟩
  have hpos : 0 < ‖c - b n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hc n))
  apply (div_le_iff₀ hpos).mp
  change d n ≤ D
  by_cases hn : n < N
  · have := Finset.single_le_sum (f := d) (fun n _ => hd n) (Finset.mem_range.mpr hn)
    dsimp [D]
    linarith
  have hn' := hN n (by omega)
  have he' : ‖a n‖ ≤ ‖c - b n‖ + ‖c‖ + M := by
    have H := norm_add_le (a n - b n) (b n)
    have H' := norm_add_le (b n - c) c
    rw [sub_add_cancel, norm_sub_rev] at H H'
    linarith [hp n]
  refine le_trans ?_ hD
  dsimp [d]
  rw [max_eq_right (by linarith [norm_nonneg c, hM] : 1 ≤ ‖a n‖)]
  apply (div_le_iff₀ hpos).mpr
  linarith

lemma normalized_bound {c a b w : ℂ} {D M : ℝ} (hD : 0 < D)
    (hca : w ≠ a) (hc : c ≠ b) (hd : max 1 ‖a‖ ≤ D * ‖c - b‖)
    (hp : ‖b - a‖ ≤ M) :
    ‖factor c a b w - 1‖ ≤ (D * M) * (‖w - c‖ / (‖w - a‖ * max 1 ‖a‖)) := by
  rw [factor_sub_one hca hc, norm_div, norm_mul, norm_mul]
  have hw : 0 < ‖w - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hca)
  have hcb : 0 < ‖c - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
  have hq : 0 < max 1 ‖a‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  calc
    _ ≤ (‖w - c‖ * M) / (‖w - a‖ * (max 1 ‖a‖ / D)) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hp (norm_nonneg (w - c)))
        (by positivity)
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mpr (by simpa [mul_comm] using hd)) hw.le)
    _ = _ := by field_simp [hw.ne', hq.ne', hD.ne']


lemma log_le_log_one_add_norm (u : ℂ) : Real.log ‖u‖ ≤ Real.log (1 + ‖u - 1‖) := by
  by_cases h : u = 0
  · rw [h, norm_zero, Real.log_zero]
    exact Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))
  have H := norm_add_le (u - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one, add_comm] at H
  exact Real.log_le_log (norm_pos_iff.mpr h) H

lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)]

lemma raw_log_majorized {F : ℂ → ℂ} {c w : ℂ} {a b : ℕ → ℂ} {m : ℕ → ℕ}
    (hFw : F w ≠ 0) (hs : Summable fun n => logTerm c a b m n w)
    {d : ℕ → ℝ} (hd : Summable d) (hd₀ : ∀ n, 0 ≤ d n)
    (hb : ∀ n, (m n : ℝ) * Real.log (1 + ‖factor c (a n) (b n) w - 1‖) ≤ d n) :
    max (Real.log ‖replacedRaw F c a b m w‖) 0 ≤ max (Real.log ‖F w‖) 0 + ∑' n, d n := by
  classical
  have hsum : 0 ≤ ∑' n, d n := tsum_nonneg hd₀
  apply max_le
  swap
  · positivity
  by_cases hw : w ∈ range b
  · rw [replacedRaw, if_pos hw, norm_zero, Real.log_zero]
    positivity
  rw [replacedRaw, if_neg hw, norm_mul, Real.log_mul (norm_pos_iff.mpr hFw).ne'
    (norm_pos_iff.mpr (Complex.exp_ne_zero _)).ne', Complex.norm_exp, Real.log_exp]
  have H : (∑' n, logTerm c a b m n w).re ≤ ∑' n, d n := by
    change Complex.reCLM (∑' n, logTerm c a b m n w) ≤ _
    rw [Complex.reCLM.map_tsum hs]
    apply Summable.tsum_le_tsum _ (Complex.reCLM.summable hs) hd
    intro n
    change ((m n : ℂ) * Complex.log (factor c (a n) (b n) w)).re ≤ d n
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.log_re]
    exact (mul_le_mul_of_nonneg_left (log_le_log_one_add_norm _) (by positivity)).trans (hb n)
  exact add_le_add (le_max_left _ _) H

lemma good_radius {a : ℕ → ℂ} {m : ℕ → ℕ} {K : ℝ} (hK : 0 < K)
    (hm : ∀ n, 0 < m n)
    (hfinite : ∀ r : ℝ, {n | ‖a n‖ ≤ r}.Finite)
    (hcount : ∀ (s : Finset ℕ) (r : ℝ), 1 ≤ r →
      (∀ i ∈ s, ‖a i‖ ≤ r) → ∑ i ∈ s, (m i : ℝ) ≤ K * r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ r : ℝ, R ≤ r ∧ r ≤ 2 * R ∧ ∀ n, δ ≤ |‖a n‖ - r| := by
  classical
  let δ : ℝ := 1 / (3 * (3 * K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_iff₀ (by positivity : 0 < 3 * (3 * K + 1))]
    nlinarith
  refine ⟨δ, hδ, fun R hR => ?_⟩
  let B := (hfinite (3 * R)).toFinset
  let N := B.card
  let d := R / ((N : ℝ) + 1)
  let r : ℕ → ℝ := fun j => R + (j : ℝ) * d
  have hR₀ : 0 < R := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : (N : ℝ) ≤ K * (3 * R) := by
    calc
      (N : ℝ) = ∑ n ∈ B, (1 : ℝ) := by simp [N]
      _ ≤ ∑ n ∈ B, (m n : ℝ) := Finset.sum_le_sum (fun n _ => by exact_mod_cast hm n)
      _ ≤ _ := hcount B _ (by linarith) (fun n hn => by simpa [B] using hn)
  have hdδ : 3 * δ ≤ d := by
    have hT : 1 ≤ R := hR
    dsimp [d, δ]
    have Hp : 0 < 3 * K + 1 := by positivity
    have Hp' : 0 < (N : ℝ) + 1 := by positivity
    calc
      3 * (1 / (3 * (3 * K + 1))) = 1 / (3 * K + 1) := by field_simp [Hp.ne']
      _ ≤ R / ((N : ℝ) + 1) := (div_le_div_iff₀ Hp Hp').mpr (by nlinarith)
  have hr (j : ℕ) (hj : j ≤ N) : R ≤ r j ∧ r j ≤ 2 * R := by
    have H : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    dsimp [r, d]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have H' : (j : ℝ) * (R / ((N : ℝ) + 1)) ≤ R := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (N : ℝ) + 1)]
        nlinarith
      linarith
  have hex : ∃ j ∈ Finset.range (N + 1), ∀ n ∈ B, δ ≤ |‖a n‖ - r j| := by
    by_contra! h
    choose f hf hf' using h
    have H : Set.InjOn (fun j : ℕ => if hj : j ∈ Finset.range (N + 1) then f j hj else 0)
        (↑(Finset.range (N + 1)) : Set ℕ) := by
      intro i hi j hj hij
      change i ∈ Finset.range (N + 1) at hi
      change j ∈ Finset.range (N + 1) at hj
      simp only [dif_pos hi, dif_pos hj] at hij
      have h₁ := hf' i hi
      have h₂ := hf' j hj
      rw [hij] at h₁
      have H' : |r i - r j| < 2 * δ := by
        calc
          _ ≤ |r i - ‖a (f j hj)‖| + |‖a (f j hj)‖ - r j| := abs_sub_le _ _ _
          _ < _ := by rw [abs_sub_comm (r i)]; linarith
      by_contra he
      have H₀ : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
        rcases lt_or_gt_of_ne he with hlt | hgt
        · have Hlt : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have Hgt : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hrd : r i - r j = ((i : ℝ) - (j : ℝ)) * d := by dsimp [r]; ring
      rw [hrd, abs_mul, abs_of_pos hd] at H'
      have Hd := mul_le_mul_of_nonneg_right H₀ hd.le
      linarith
    have H' := Finset.card_le_card_of_injOn
      (s := Finset.range (N + 1)) (t := B)
      (fun j : ℕ => if hj : j ∈ Finset.range (N + 1) then f j hj else 0)
      (fun j hj => by
        change (if hj' : j ∈ Finset.range (N + 1) then f j hj' else 0) ∈ B
        have hj' : j ∈ Finset.range (N + 1) := hj
        rw [dif_pos hj']
        exact hf j hj') H
    simp [N] at H'
  obtain ⟨j, hj, hj'⟩ := hex
  obtain ⟨hlo, hhi⟩ := hr j (by have := Finset.mem_range.mp hj; omega)
  refine ⟨r j, hlo, hhi, fun n => ?_⟩
  by_cases hn : n ∈ B
  · exact hj' n hn
  · have hnot : 3 * R < ‖a n‖ := by
      exact lt_of_not_ge (by simpa [B] using hn)
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma sqrt_le_of_one_le {q : ℝ} (hq : 1 ≤ q) : Real.sqrt q ≤ q := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr hq)]

lemma replaced_exponential_type {F G : ℂ → ℂ} {c : ℂ} {a b : ℕ → ℂ} {m : ℕ → ℕ}
    {M K C A D : ℝ} (hk : 0 < K) (hD : 0 < D) (hM : 0 ≤ M) (hC : 0 < C) (hA : 0 ≤ A)
    (hGd : Differentiable ℂ G) (hF : ∀ w, ‖F w‖ ≤ C * Real.exp (A * ‖w‖))
    (hFw : ∀ w, w ∉ range a → F w ≠ 0)
    (hG : ∀ w, w ∉ range a → G w = replacedRaw F c a b m w)
    (hc : ∀ n, c ≠ b n) (hp : ∀ n, ‖b n - a n‖ ≤ M)
    (hD' : ∀ n, max 1 ‖a n‖ ≤ D * ‖c - b n‖)
    (hm : ∀ n, 0 < m n)
    (ha : ∀ T : ℝ, ∃ N : ℕ, ∀ n ≥ N, T < ‖a n‖)
    (hfinite : ∀ r : ℝ, {n | ‖a n‖ ≤ r}.Finite)
    (hcount : ∀ (s : Finset ℕ) (r : ℝ), 1 ≤ r →
      (∀ i ∈ s, ‖a i‖ ≤ r) → ∑ i ∈ s, (m i : ℝ) ≤ K * r)
    (hs : Summable fun i => (m i : ℝ) / (max 1 ‖a i‖ * Real.sqrt (max 1 ‖a i‖))) :
    ∃ C' A' : ℝ, 0 < C' ∧ 0 ≤ A' ∧ ∀ w, ‖G w‖ ≤ C' * Real.exp (A' * ‖w‖) := by
  classical
  obtain ⟨δ, hδ, hrad⟩ := good_radius hk hm hfinite hcount
  let E : ℝ := D * M
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let B : ℝ := E * (1 + (1 + ‖c‖) / δ)
  let L : ℝ := 2 * E * (1 + ‖c‖)
  let q : ℕ → ℝ := fun n => max 1 ‖a n‖
  let s : ℕ → ℝ := fun n => (m n : ℝ) / (q n * Real.sqrt (q n))
  let T : ℝ := ∑' n, s n
  let P : ℝ := A + 2 * B * K + L * T
  have hq (n : ℕ) : 1 ≤ q n := le_max_left _ _
  have hq₀ (n : ℕ) : 0 < q n := zero_lt_one.trans_le (hq n)
  have hs₀ (n : ℕ) : 0 ≤ s n := by dsimp [s]; positivity
  have hT : 0 ≤ T := tsum_nonneg hs₀
  have hP : 0 ≤ P := by dsimp [P, B, L]; positivity
  refine ⟨Real.exp (max (Real.log C) 0 + 2 * P), 2 * P, by positivity, by positivity, ?_⟩
  intro x
  let R := ‖x‖ + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x]
  obtain ⟨r, hr₀, hr₁, hrδ⟩ := hrad R hR
  have hr : 1 ≤ r := hR.trans hr₀
  have hr' : 0 < r := by linarith
  obtain ⟨N, _, _, hsum⟩ := tail_analytic (show 0 < r + 1 by linarith) hc hM hp ha hs
  let S := (hfinite (2 * r)).toFinset
  let near : ℕ → ℝ := fun n => if n ∈ S then B * (m n : ℝ) else 0
  let d : ℕ → ℝ := fun n => near n + (L * r) * s n
  have hnear : Summable near := summable_of_ne_finset_zero (s := S) (by intro n hn; simp [near, hn])
  have hd : Summable d := hnear.add (hs.mul_left (L * r))
  have hd₀ (n : ℕ) : 0 ≤ d n := by dsimp [d, near, B, L]; split <;> positivity
  have hsumD : ∑' n, d n ≤ (2 * B * K + L * T) * r := by
    change (∑' n, (near n + (L * r) * s n)) ≤ _
    rw [hnear.tsum_add (hs.mul_left _), tsum_mul_left,
      tsum_eq_sum (s := S) (f := near) (by intro n hn; simp [near, hn])]
    simp only [near, Finset.sum_ite_mem, Finset.inter_self, ← Finset.mul_sum]
    have H := hcount S (2 * r) (by linarith) (fun n hn => by simpa [S] using hn)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have H' := mul_le_mul_of_nonneg_left H hB
    change _ ≤ (2 * B * K + L * (∑' n, s n)) * r
    linarith
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere 0 r) :
      ‖G w‖ ≤ Real.exp (max (Real.log C) 0 + P * r) := by
    have hwr : ‖w‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
    have hδa (n : ℕ) : δ ≤ ‖w - a n‖ := by
      have hh := abs_norm_sub_norm_le (a n) w
      rw [hwr, norm_sub_rev] at hh
      exact (hrδ n).trans hh
    have haway : w ∉ range a := by
      rintro ⟨n, hn⟩
      have hh := hδa n
      simp only [hn, sub_self, norm_zero] at hh
      linarith
    have hne (n : ℕ) : w ≠ a n := fun e => haway ⟨n, e.symm⟩
    have hterm (n : ℕ) :
        (m n : ℝ) * Real.log (1 + ‖factor c (a n) (b n) w - 1‖) ≤ d n := by
      have hfact := normalized_bound hD (hne n) (hc n) (hD' n) (hp n)
      have hd' : 0 < ‖w - a n‖ := hδ.trans_le (hδa n)
      have htail : 0 ≤ (L * r) * s n := by dsimp [L]; positivity
      have hlog := log_one_add_le (norm_nonneg (factor c (a n) (b n) w - 1))
      have hc' : ‖w - c‖ ≤ ‖w - a n‖ + (1 + ‖c‖) * q n := by
        have h1 := norm_add_le (w - a n) (a n - c)
        rw [sub_add_sub_cancel] at h1
        have h2 := norm_sub_le (a n) c
        have h3 : ‖a n‖ ≤ q n := le_max_right _ _
        nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr (hq n))]
      by_cases hn : n ∈ S
      · have hbnd : ‖w - c‖ / (‖w - a n‖ * q n) ≤ 1 + (1 + ‖c‖) / δ := by
          calc
            _ ≤ (‖w - a n‖ + (1 + ‖c‖) * q n) / (‖w - a n‖ * q n) :=
              div_le_div_of_nonneg_right hc' (by positivity)
            _ = 1 / q n + (1 + ‖c‖) / ‖w - a n‖ := by
              field_simp [hd'.ne', (hq₀ n).ne']
            _ ≤ _ := add_le_add
              ((div_le_iff₀ (hq₀ n)).mpr (by simpa using hq n))
              (div_le_div_of_nonneg_left (by positivity) hδ (hδa n))
        have hh := (hlog.trans hfact).trans (mul_le_mul_of_nonneg_left hbnd hE)
        dsimp [d, near]
        rw [if_pos hn]
        refine le_trans ?_ (le_add_of_nonneg_right htail)
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      · have hfar : 2 * r < ‖a n‖ := lt_of_not_ge (by simpa [S] using hn)
        have hqe : q n = ‖a n‖ := max_eq_right (by linarith)
        have hv : q n / 2 ≤ ‖w - a n‖ := by
          have hh := norm_add_le (a n - w) w
          rw [sub_add_cancel, norm_sub_rev, hwr] at hh
          rw [hqe]
          linarith
        have hv' : ‖w - c‖ ≤ (1 + ‖c‖) * r := by
          have hh := norm_sub_le w c
          rw [hwr] at hh
          nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hr)]
        have hh : ‖w - c‖ / (‖w - a n‖ * q n) ≤
            2 * ((1 + ‖c‖) * r) / (q n * Real.sqrt (q n)) := by
          calc
            _ ≤ ((1 + ‖c‖) * r) / ((q n / 2) * q n) :=
              div_le_div₀ (by positivity) hv' (by positivity) (by gcongr)
            _ = (2 * ((1 + ‖c‖) * r)) / (q n * q n) := by ring
            _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by gcongr; exact sqrt_le_of_one_le (hq n))
        dsimp [d, near]
        rw [if_neg hn, zero_add]
        calc
          _ ≤ (m n : ℝ) * (E * (2 * ((1 + ‖c‖) * r) / (q n * Real.sqrt (q n)))) :=
            mul_le_mul_of_nonneg_left ((hlog.trans hfact).trans
              (mul_le_mul_of_nonneg_left hh hE)) (by positivity)
          _ = _ := by dsimp [L, s]; ring
    have hwball : w ∈ Metric.ball 0 (r + 1) := by
      simp [Metric.mem_ball, dist_eq_norm, hwr]
    have hmaj := raw_log_majorized (hFw w haway) (hsum w hwball) hd hd₀ hterm
    rw [← hG w haway] at hmaj
    have hf' : max (Real.log ‖F w‖) 0 ≤ max (Real.log C) 0 + A * r := by
      have hl := Real.log_le_log (norm_pos_iff.mpr (hFw w haway)) (hF w)
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, hwr] at hl
      exact max_le (by linarith [le_max_left (Real.log C) 0]) (by positivity)
    by_cases hw₀ : G w = 0
    · simp [hw₀, le_of_lt (Real.exp_pos _)]
    have hbnd : Real.log ‖G w‖ ≤ max (Real.log C) 0 + P * r := by
      dsimp [P]
      linarith [le_max_left (Real.log ‖G w‖) 0]
    simpa [Real.exp_log (norm_pos_iff.mpr hw₀)] using Real.exp_le_exp.mpr hbnd
  have hx : x ∈ Metric.closedBall 0 r := by
    apply mem_closedBall_iff_norm.mpr
    rw [sub_zero]
    dsimp [R] at hr₀
    linarith
  have hfront : frontier (Metric.ball (0 : ℂ) r) = Metric.sphere 0 r :=
    frontier_ball _ hr'.ne'
  have hclosure : closure (Metric.ball (0 : ℂ) r) = Metric.closedBall 0 r :=
    closure_ball _ hr'.ne'
  have H := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := r))
    hGd.diffContOnCl (by simpa only [hfront] using hcircle) (by rwa [hclosure])
  refine H.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [R] at hr₁
  nlinarith [mul_le_mul_of_nonneg_left hr₁ hP]

lemma log_one_add_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 2 * Real.sqrt t := by
  have H := Real.sq_sqrt ht
  have hs := Real.sqrt_nonneg t
  calc
    _ ≤ Real.log ((1 + Real.sqrt t)^2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log (1 + Real.sqrt t) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith [log_one_add_le hs]

noncomputable def axisProfile (c : ℂ) (x : ℝ) : ℝ :=
  Real.sqrt (|x| + ‖c‖) / (1 + x ^ 2)

noncomputable def nearProfile (a : ℂ) (q x : ℝ) : ℝ :=
  (Icc (a.re - q / 2) (a.re + q / 2)).indicator (fun x => |x - a.re| ^ (-(1 / 2) : ℝ)) x

lemma factor_axis_majorized {c a b : ℂ} {M D x : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (hc : c ≠ b) (hd : max 1 ‖a‖ ≤ D * ‖c - b‖) (hp : ‖b - a‖ ≤ M)
    (hx : x ≠ a.re) :
    Real.log (1 + ‖factor c a b (x : ℂ) - 1‖) / (1 + x ^ 2) ≤
      (D * M * (4 + 2 * ‖c‖)) * (axisProfile c x / (max 1 ‖a‖ * Real.sqrt (max 1 ‖a‖))) +
        (8 * Real.sqrt (D * M * (2 + ‖c‖))) *
          (nearProfile a (max 1 ‖a‖) x / (max 1 ‖a‖)^2) := by
  let q := max 1 ‖a‖
  let E := D * M
  let u := ‖(x : ℂ) - c‖ / (‖(x : ℂ) - a‖ * q)
  let d := ‖(x : ℂ) - a‖
  let X := |x| + ‖c‖
  let k := 4 + 2 * ‖c‖
  have hq : 1 ≤ q := le_max_left _ _
  have hq' : 0 < q := by linarith
  have haq : ‖a‖ ≤ q := le_max_right _ _
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hxa : (x : ℂ) ≠ a := by
    intro he
    exact hx (by simpa using congrArg Complex.re he)
  have he : |x - a.re| ≤ d := by
    simpa [d] using Complex.abs_re_le_norm ((x : ℂ) - a)
  have he₀ : 0 < |x - a.re| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hd' : 0 < d := he₀.trans_le he
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hf := normalized_bound hD hxa hc hd hp
  have hxnorm : ‖(x : ℂ)‖ = |x| := by simp
  have hnx : ‖(x : ℂ) - c‖ ≤ X := by
    simpa [X, hxnorm] using norm_sub_le (x : ℂ) c
  have H₁ : 0 ≤ axisProfile c x := by unfold axisProfile; positivity
  have H₂ : 0 ≤ nearProfile a q x := by
    classical
    unfold nearProfile
    rw [Set.indicator_apply]
    split <;> positivity
  have hW : 0 < 1 + x ^ 2 := by positivity
  change _ ≤ (E * k) * (axisProfile c x / (q * Real.sqrt q)) +
    (8 * Real.sqrt (E * (2 + ‖c‖))) * (nearProfile a q x / q ^ 2)
  by_cases h : q / 2 ≤ d
  · have hnx' : ‖(x : ℂ) - c‖ ≤ d + (1 + ‖c‖) * q := by
      have hh := norm_add_le ((x : ℂ) - a) (a - c)
      rw [sub_add_sub_cancel] at hh
      change ‖(x : ℂ) - c‖ ≤ d + ‖a - c‖ at hh
      nlinarith [norm_sub_le a c, mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hq)]
    have hu₂ : u * q ≤ k := by
      have hdq : q ≤ 2 * d := by linarith
      have H := mul_le_mul_of_nonneg_left hdq (by positivity : 0 ≤ 1 + ‖c‖)
      have Hun : ‖(x : ℂ) - c‖ ≤ k * d := by dsimp [k]; nlinarith
      have Hu := (div_le_iff₀ hd').mpr Hun
      calc
        u * q = ‖(x : ℂ) - c‖ / d := by
          change ‖(x : ℂ) - c‖ / (d * q) * q = _
          field_simp [hd'.ne', hq'.ne']
        _ ≤ _ := Hu
    have hu₁ : u * q^2 ≤ k * X := by
      have hup : u * (d * q) = ‖(x : ℂ) - c‖ := div_mul_cancel₀ _ (by positivity)
      have H := mul_le_mul_of_nonneg_left (show q ≤ 2 * d by linarith)
        (mul_nonneg hu hq'.le)
      have H' := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ k by dsimp [k]; linarith [norm_nonneg c]) hX
      linarith [show u * q ^ 2 ≤ 2 * (u * (d * q)) by nlinarith only [H]]
    have hsq : (u * (q * Real.sqrt q)) ^ 2 ≤ (k * Real.sqrt X) ^ 2 := by
      calc
        _ = (u * q^2) * (u * q) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hq'.le]
          ring
        _ ≤ (k * X) * k := mul_le_mul hu₁ hu₂ (by positivity) (by positivity)
        _ = _ := by rw [mul_pow, Real.sq_sqrt hX]; ring
    have hbound : u ≤ k * Real.sqrt X / (q * Real.sqrt q) :=
      (le_div_iff₀ (by positivity)).mpr ((sq_le_sq₀ (by positivity) (by positivity)).mp hsq)
    have hf' := (log_one_add_le (norm_nonneg _)).trans (hf.trans (mul_le_mul_of_nonneg_left hbound hE))
    apply le_trans (div_le_div_of_nonneg_right hf' hW.le)
    have hnon : 0 ≤ (8 * Real.sqrt (E * (2 + ‖c‖))) * (nearProfile a q x / q ^ 2) :=
      by positivity
    apply le_trans _ (le_add_of_nonneg_right hnon)
    dsimp [axisProfile, X, E]
    ring_nf
    exact le_rfl
  · have hnear : d < q / 2 := lt_of_not_ge h
    have hnum : ‖(x : ℂ) - c‖ ≤ (2 + ‖c‖) * q := by
      have H := norm_add_le ((x : ℂ) - a) a
      rw [sub_add_cancel, hxnorm] at H
      change |x| ≤ d + ‖a‖ at H
      nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hq)]
    have hu' : u ≤ (2 + ‖c‖) / |x - a.re| := by
      change ‖(x : ℂ) - c‖ / (d * q) ≤ _
      calc
        _ ≤ ((2 + ‖c‖) * q) / (d * q) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 + ‖c‖) / d := by field_simp [hq'.ne', hd'.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) he₀ he
    have hlog := (log_one_add_le_two_sqrt (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hf.trans (mul_le_mul_of_nonneg_left hu' hE)))
        (by norm_num : (0 : ℝ) ≤ 2))
    have hpow : 0 ≤ |x - a.re| ^ (-(1 / 2) : ℝ) := by positivity
    have hlog' : Real.log (1 + ‖factor c a b (x : ℂ) - 1‖) ≤
        (2 * Real.sqrt (E * (2 + ‖c‖))) * |x - a.re| ^ (-(1 / 2) : ℝ) := by
      calc
        _ ≤ 2 * √(E * ((2 + ‖c‖) / |x - a.re|)) := hlog
        _ = _ := by
          rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.rpow_neg he₀.le,
            ← Real.sqrt_eq_rpow, div_eq_mul_inv]
          ring
    have hW' : q ^ 2 ≤ 4 * (1 + x ^ 2) := by
      by_cases hq1 : ‖a‖ ≤ 1
      · dsimp [q]
        rw [max_eq_left hq1]
        nlinarith [sq_nonneg x]
      have hqa : q = ‖a‖ := max_eq_right (le_of_not_ge hq1)
      have H := norm_add_le (a - (x : ℂ)) (x : ℂ)
      rw [sub_add_cancel, norm_sub_rev, hxnorm, ← hqa] at H
      have H' : q ≤ 2 * |x| := by change q ≤ d + |x| at H; linarith
      rw [← sq_abs x]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * |x| + q) (sub_nonneg.mpr H')]
    have hI : x ∈ Icc (a.re - q / 2) (a.re + q / 2) := by
      have H := abs_le.mp (he.trans hnear.le)
      exact ⟨by linarith [H.1], by linarith [H.2]⟩
    rw [nearProfile, Set.indicator_of_mem hI]
    apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ (E * k) *
      (axisProfile c x / (q * Real.sqrt q))))
    apply le_trans (div_le_div_of_nonneg_right hlog' hW.le)
    have hden : 1 / (1 + x ^ 2) ≤ 4 / q ^ 2 :=
      (div_le_div_iff₀ hW (show 0 < q^2 by positivity)).mpr (by simpa using hW')
    calc
      _ = ((2 * Real.sqrt (E * (2 + ‖c‖))) * |x - a.re| ^ (-(1 / 2) : ℝ)) *
          (1 / (1 + x ^ 2)) := by ring
      _ ≤ ((2 * Real.sqrt (E * (2 + ‖c‖))) * |x - a.re| ^ (-(1 / 2) : ℝ)) *
          (4 / q ^ 2) := by gcongr
      _ = _ := by ring

lemma realNegPreserving : MeasurePreserving (fun x : ℝ => -x) volume volume := by
  exact Measure.measurePreserving_neg volume

lemma axisProfile_integrable (c : ℂ) : Integrable (axisProfile c) volume := by
  let f := axisProfile c
  have hf : Continuous f := by
    unfold f axisProfile
    exact (Real.continuous_sqrt.comp (continuous_abs.add continuous_const)).div
      (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)
  let s := Icc (-1 : ℝ) 1
  let g : ℝ → ℝ := (Ioi 1).indicator (fun x => x ^ (-(3 / 2) : ℝ))
  have hs : Integrable (s.indicator f) volume :=
    hf.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hg : Integrable g volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).integrable_indicator measurableSet_Ioi
  have hg₀ (x : ℝ) : 0 ≤ g x := by
    unfold g
    by_cases h : x ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem h]
      exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt (mem_Ioi.mp h))) _
    · rw [indicator_of_notMem h]
  have hneg : Integrable (fun x => g (-x)) volume :=
    realNegPreserving.integrable_comp_of_integrable hg
  let B := Real.sqrt (1 + ‖c‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have H := hs.add ((hg.add hneg).const_mul B)
  apply H.mono' hf.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  have hf₀ : 0 ≤ f x := by dsimp [f, axisProfile]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hf₀]
  change f x ≤ s.indicator f x + B * (g x + g (-x))
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact le_add_of_nonneg_right (mul_nonneg hB (add_nonneg (hg₀ x) (hg₀ (-x))))
  have hlarge : 1 < |x| := by
    by_contra! h
    exact hx (abs_le.mp h)
  have hx' : 0 < |x| := by linarith
  have h₁ : |x| + ‖c‖ ≤ (1 + ‖c‖) * |x| := by
    nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hlarge.le)]
  have h₂ : Real.sqrt |x| / (1 + x ^ 2) ≤ |x| ^ (-(3 / 2) : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + x ^ 2)).mpr
    have H' : |x| ^ (-(3 / 2) : ℝ) * x^2 = √|x| := by
      rw [← sq_abs x, ← Real.rpow_natCast, ← Real.rpow_add hx', Real.sqrt_eq_rpow]
      norm_num
    rw [mul_add, mul_one, H']
    exact le_add_of_nonneg_left (by positivity)
  have hfg : f x ≤ B * |x| ^ (-(3 / 2) : ℝ) := by
    dsimp [f, axisProfile]
    calc
      _ ≤ Real.sqrt ((1 + ‖c‖) * |x|) / (1 + x^2) :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h₁) (by positivity)
      _ = B * (Real.sqrt |x| / (1 + x ^ 2)) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + ‖c‖)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hB
  refine hfg.trans ?_
  rw [indicator_of_notMem hx, zero_add]
  apply mul_le_mul_of_nonneg_left _ hB
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hlarge ⊢
    rw [show g x = x ^ (-(3 / 2) : ℝ) from indicator_of_mem hlarge _]
    exact le_add_of_nonneg_right (hg₀ _)
  · rw [abs_of_neg (lt_of_not_ge h)] at hlarge ⊢
    rw [show g (-x) = (-x) ^ (-(3 / 2) : ℝ) from indicator_of_mem hlarge _]
    exact le_add_of_nonneg_left (hg₀ _)

lemma nearProfile_integrable (a : ℂ) {q : ℝ} (hq : 0 < q) :
    Integrable (nearProfile a q) volume ∧
      (∫ x, nearProfile a q x) ≤ 4 * Real.sqrt q := by
  let r := q / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let g : ℝ → ℝ := (Icc 0 r).indicator (fun x => x ^ (-(1 / 2) : ℝ))
  have hv : (∫ x : ℝ in 0..r, x ^ (-(1 / 2) : ℝ)) = 2 * Real.sqrt r := by
    rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
    norm_num
    ring
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 r := by
    by_contra hb
    rw [intervalIntegral.integral_undef hb] at hv
    have := Real.sqrt_pos_of_pos hr
    linarith
  have hg : Integrable g volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mp hi).integrable_indicator measurableSet_Icc
  have hgr : Integrable (fun x => g (-x)) volume := realNegPreserving.integrable_comp_of_integrable hg
  have hval : (∫ x, g x) = 2 * Real.sqrt r := by
    unfold g
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.le, hv]
  have hgn (x : ℝ) : 0 ≤ g x := by
    unfold g
    by_cases h : x ∈ Icc 0 r
    · rw [indicator_of_mem h]
      exact Real.rpow_nonneg h.1 _
    · rw [indicator_of_notMem h]
  let H : ℝ → ℝ := fun x => g (x - a.re) + g (-(x - a.re))
  have hH : Integrable H volume := (hg.comp_sub_right _).add (hgr.comp_sub_right _)
  have hp (x : ℝ) : 0 ≤ nearProfile a q x := by
    classical
    unfold nearProfile
    rw [Set.indicator_apply]
    split <;> positivity
  have hh (x : ℝ) : nearProfile a q x ≤ H x := by
    change (Icc (a.re - r) (a.re + r)).indicator (fun x => |x - a.re| ^ (-(1 / 2) : ℝ)) x ≤ _
    by_cases h : x ∈ Icc (a.re - r) (a.re + r)
    · rw [indicator_of_mem h]
      have habs : |x - a.re| ∈ Icc 0 r :=
        ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      rw [← show g |x - a.re| = |x - a.re| ^ (-(1 / 2) : ℝ) from indicator_of_mem habs _]
      change g |x - a.re| ≤ g (x - a.re) + g (-(x - a.re))
      by_cases hn : 0 ≤ x - a.re
      · rw [abs_of_nonneg hn]
        exact le_add_of_nonneg_right (hgn _)
      · rw [abs_of_neg (lt_of_not_ge hn)]
        exact le_add_of_nonneg_left (hgn _)
    · rw [indicator_of_notMem h]
      exact add_nonneg (hgn _) (hgn _)
  have hm : Measurable (nearProfile a q) := by
    unfold nearProfile
    have hma : Measurable (fun x : ℝ => |x - a.re|) :=
      continuous_abs.measurable.comp (continuous_id.sub continuous_const).measurable
    exact (Measurable.pow_const hma _).indicator measurableSet_Icc
  have hI := hH.mono' hm.aestronglyMeasurable (Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]
    exact hh x))
  refine ⟨hI, (integral_mono hI hH hh).trans ?_⟩
  have he : (∫ x, H x) = 4 * Real.sqrt r := by
    unfold H
    rw [integral_add (hg.comp_sub_right _) (hgr.comp_sub_right _),
      integral_sub_right_eq_self g a.re,
      integral_sub_right_eq_self (fun y : ℝ => g (-y)) a.re]
    rw [show (∫ x : ℝ, g (-x)) = ∫ x, g x from
      realNegPreserving.integral_comp' (f := MeasurableEquiv.neg ℝ) g, hval]
    ring
  rw [he]
  gcongr
  dsimp [r]
  linarith

lemma integrate_nonnegative_series {d : ℕ → ℝ → ℝ} {w : ℕ → ℝ}
    (hd : ∀ n, Measurable (d n)) (hpos : ∀ n x, 0 ≤ d n x)
    (hi : ∀ n, Integrable (d n) volume) (hw : Summable w)
    (hw' : ∀ n, (∫ x, d n x) ≤ w n) :
    Integrable (fun x => ∑' n, d n x) volume ∧ ∀ᵐ x ∂volume, Summable (fun n => d n x) := by
  let D : ℝ → ENNReal := fun x => ∑' n, ENNReal.ofReal (d n x)
  have hD : Measurable D := Measurable.tsum (fun n => (hd n).ennreal_ofReal)
  have hlin : (∫⁻ x, D x ∂volume) < ⊤ := by
    unfold D
    rw [lintegral_tsum (fun n => (hd n).ennreal_ofReal.aemeasurable)]
    have hb (n : ℕ) : (∫⁻ x, ENNReal.ofReal (d n x) ∂volume) ≤ ENNReal.ofReal (w n) := by
      have h := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hpos n))
        (hd n).aestronglyMeasurable (μ := volume)
      have ht : (∫⁻ x, ENNReal.ofReal (d n x) ∂volume) ≠ ⊤ := by
        have hfin := (hasFiniteIntegral_iff_norm _).mp (hi n).2
        apply ne_of_lt
        convert hfin using 1
        apply lintegral_congr
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos n x)]
      rw [← ENNReal.ofReal_toReal ht, ← h]
      exact ENNReal.ofReal_le_ofReal (hw' n)
    have hw₀ (n : ℕ) : 0 ≤ w n := (integral_nonneg (hpos n)).trans (hw' n)
    exact (ENNReal.tsum_le_tsum hb).trans_lt
      (by rw [← ENNReal.ofReal_tsum_of_nonneg hw₀ hw]; exact ENNReal.ofReal_lt_top)
  have hae : ∀ᵐ x ∂volume, D x < ⊤ := ae_lt_top hD hlin.ne
  have hs : ∀ᵐ x ∂volume, Summable (fun n => d n x) := by
    filter_upwards [hae] with x hx
    let f : ℕ → NNReal := fun n => ⟨d n x, hpos n x⟩
    change Summable (fun n => (f n : ℝ))
    apply NNReal.summable_coe.mpr
    apply ENNReal.tsum_coe_ne_top_iff_summable.mp
    have he (n : ℕ) : ENNReal.ofReal (d n x) = (f n : ENNReal) :=
      ENNReal.ofReal_eq_coe_nnreal (hpos n x)
    exact ne_of_lt (by simpa only [D, he] using hx)
  refine ⟨⟨(Measurable.tsum hd).aestronglyMeasurable, ?_⟩, hs⟩
  apply (hasFiniteIntegral_iff_norm _).mpr
  convert hlin using 1
  apply lintegral_congr_ae
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun n => hpos n x)),
    ENNReal.ofReal_tsum_of_nonneg (fun n => hpos n x) hx]

lemma replaced_axis_integrable {F G : ℂ → ℂ} {c : ℂ} {a b : ℕ → ℂ} {m : ℕ → ℕ}
    {M D : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (hGd : Differentiable ℂ G)
    (hFw : ∀ w, w ∉ range a → F w ≠ 0)
    (hG : ∀ w, w ∉ range a → G w = replacedRaw F c a b m w)
    (hc : ∀ n, c ≠ b n) (hp : ∀ n, ‖b n - a n‖ ≤ M)
    (hd : ∀ n, max 1 ‖a n‖ ≤ D * ‖c - b n‖)
    (ha : ∀ T : ℝ, ∃ N : ℕ, ∀ n ≥ N, T < ‖a n‖)
    (hs : Summable fun i => (m i : ℝ) / (max 1 ‖a i‖ * Real.sqrt (max 1 ‖a i‖)))
    (hF : Integrable (fun x : ℝ => max (Real.log ‖F (x : ℂ)‖) 0 / (1 + x^2)) volume) :
    Integrable (fun x : ℝ => max (Real.log ‖G (x : ℂ)‖) 0 / (1 + x^2)) volume := by
  let q : ℕ → ℝ := fun n => max 1 ‖a n‖
  let s : ℕ → ℝ := fun n => (m n : ℝ) / (q n * Real.sqrt (q n))
  let C₁ := D * M * (4 + 2 * ‖c‖)
  let C₂ := 8 * Real.sqrt (D * M * (2 + ‖c‖))
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hq (n : ℕ) : 0 < q n := zero_lt_one.trans_le (le_max_left _ _)
  let d : ℕ → ℝ → ℝ := fun n x =>
    (C₁ * s n) * axisProfile c x + (C₂ * (m n : ℝ) / (q n)^2) * nearProfile (a n) (q n) x
  have hposAX (x : ℝ) : 0 ≤ axisProfile c x := by unfold axisProfile; positivity
  have hposNP (n : ℕ) (x : ℝ) : 0 ≤ nearProfile (a n) (q n) x := by
    classical
    unfold nearProfile
    rw [Set.indicator_apply]
    split <;> positivity
  have hpos (n : ℕ) (x : ℝ) : 0 ≤ d n x := by
    have := hposAX x
    have := hposNP n x
    dsimp [d, s]
    positivity
  have hdd (n : ℕ) : Measurable (d n) := by
    have H₁ : Measurable (axisProfile c) := by
      unfold axisProfile
      exact ((continuous_abs.add continuous_const).measurable.sqrt).div (measurable_const.add (measurable_id.pow_const _))
    have H₂ : Measurable (nearProfile (a n) (q n)) := by
      unfold nearProfile
      have hma : Measurable (fun x : ℝ => |x - (a n).re|) :=
        continuous_abs.measurable.comp (continuous_id.sub continuous_const).measurable
      exact (Measurable.pow_const hma _).indicator measurableSet_Icc
    exact (measurable_const.mul H₁).add (measurable_const.mul H₂)
  have hAX := axisProfile_integrable c
  have hNP (n : ℕ) := nearProfile_integrable (a n) (hq n)
  have hi (n : ℕ) : Integrable (d n) volume :=
    (hAX.const_mul _).add ((hNP n).1.const_mul _)
  let W := C₁ * (∫ x, axisProfile c x) + 4 * C₂
  have hdInt (n : ℕ) : (∫ x, d n x) ≤ W * s n := by
    change (∫ x, ((C₁ * s n) * axisProfile c x +
      (C₂ * (m n : ℝ) / (q n)^2) * nearProfile (a n) (q n) x)) ≤ _
    rw [integral_add (hAX.const_mul _) ((hNP n).1.const_mul _), integral_const_mul, integral_const_mul]
    have hn (n : ℕ) : (C₂ * (m n : ℝ) / (q n)^2) * (4 * √(q n)) = (4 * C₂) * s n := by
      dsimp [s]
      have hsqrt : 0 < √(q n) := Real.sqrt_pos_of_pos (hq n)
      field_simp [hq n |>.ne', hsqrt.ne']
      rw [Real.sq_sqrt (hq n).le] <;> ring
    calc
      _ ≤ C₁ * s n * (∫ x, axisProfile c x) +
        (C₂ * (m n : ℝ) / (q n)^2) * (4 * √(q n)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hNP n).2 (by positivity))
      _ = _ := by rw [hn]; dsimp [W]; ring
  obtain ⟨hI, hS⟩ := integrate_nonnegative_series hdd hpos hi (hs.mul_left W) hdInt
  have hAway : ∀ᵐ x : ℝ ∂volume, x ∉ range (fun n => (a n).re) := by
    apply ae_iff.mpr
    rw [show {x : ℝ | ¬ x ∉ range (fun n => (a n).re)} = range (fun n => (a n).re) by
      ext x
      exact not_not]
    exact (countable_range (fun n => (a n).re)).measure_zero volume
  have hgm : Measurable (fun x : ℝ => max (Real.log ‖G (x : ℂ)‖) 0 / (1 + x^2)) := by
    exact (Real.measurable_log.comp (hGd.continuous.measurable.comp
      Complex.continuous_ofReal.measurable).norm).max measurable_const |>.div
        (measurable_const.add (measurable_id.pow_const _))
  apply (hF.add hI).mono' hgm.aestronglyMeasurable
  filter_upwards [hS, hAway] with x hx hxa
  have hPos : 0 < 1 + x^2 := by positivity
  have hG₀ : 0 ≤ max (Real.log ‖G (x : ℂ)‖) 0 / (1 + x^2) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hG₀]
  have haway : (x : ℂ) ∉ range a := by
    rintro ⟨n, hn⟩
    exact hxa ⟨n, by simpa using congrArg Complex.re hn⟩
  let R := ‖(x : ℂ)‖ + 1
  obtain ⟨N, _, _, hSterm⟩ := tail_analytic (show 0 < R by dsimp [R]; positivity) hc hM hp ha hs
  have hxR : (x : ℂ) ∈ Metric.ball 0 R := by simp [Metric.mem_ball, dist_eq_norm, R]
  have hd' (n : ℕ) :
      (m n : ℝ) * Real.log (1 + ‖factor c (a n) (b n) (x : ℂ) - 1‖) ≤
        (1 + x^2) * d n x := by
    have he : x ≠ (a n).re := fun h => hxa ⟨n, h.symm⟩
    have H := factor_axis_majorized hD hM (hc n) (hd n) (hp n) he
    have H' := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (m n : ℝ))
    rw [mul_comm (1 + x^2) (d n x)]
    apply (div_le_iff₀ hPos).mp
    calc
      _ = (m n : ℝ) * (Real.log (1 + ‖factor c (a n) (b n) (x : ℂ) - 1‖) / (1 + x^2)) := by ring
      _ ≤ _ := H'
      _ = _ := by dsimp [d, C₁, C₂, s, q]; ring
  have H := raw_log_majorized (hFw (x : ℂ) haway) (hSterm (x : ℂ) hxR)
    (hx.mul_left (1 + x^2)) (fun n => mul_nonneg hPos.le (hpos n x)) hd'
  rw [← hG (x : ℂ) haway, tsum_mul_left] at H
  apply (div_le_iff₀ hPos).mpr
  simp only [Pi.add_apply]
  refine H.trans_eq ?_
  field_simp [hPos.ne'] <;> ring

end OMA.P_mo_469227

open OMA.S_mo_469227 OMA.P_mo_469227

theorem OMA.solution : type_of% @OMA.S_mo_469227.main := by
  classical
  intro F z p hF hz hzeros
  rintro ⟨M, hp⟩
  let b := fun n => z n + p n
  let m := fun n => OMA.P_mo_469227.multiplicity F (z n)
  have hb : ∀ n, ‖b n - z n‖ ≤ M := by
    intro n
    simpa [b] using hp n
  have hM : 0 ≤ M := (norm_nonneg (p 0)).trans (hp 0)
  obtain ⟨hF₀, hFd, ⟨C, A, hC, hA, hgrow⟩, hFint⟩ := hF
  let U : Set ℝ := range (fun n => (z n).re) ∪ range (fun n => (b n).re)
  have he : ∃ t : ℝ, t ∉ U := by
    by_contra! h
    exact Set.not_countable_univ (α := ℝ)
      ((Set.eq_univ_of_forall h) ▸ ((countable_range _).union (countable_range _) : U.Countable))
  obtain ⟨t, ht⟩ := he
  let c : ℂ := t
  have hc : c ∉ range z ∪ range b := by
    intro h
    rcases h with hz₀ | hb₀
    · obtain ⟨n, hn⟩ := hz₀
      exact ht (Or.inl ⟨n, by simpa [c] using congrArg Complex.re hn⟩)
    · obtain ⟨n, hn⟩ := hb₀
      exact ht (Or.inr ⟨n, by simpa [c] using congrArg Complex.re hn⟩)
  have hca (n : ℕ) : c ≠ z n := fun h => hc (Or.inl ⟨n, h.symm⟩)
  have hcb (n : ℕ) : c ≠ b n := fun h => hc (Or.inr ⟨n, h.symm⟩)
  have hz' (x : ℂ) : F x = 0 ↔ x ∈ range z := by rw [hzeros]; rfl
  have hFc : F c ≠ 0 := fun h => hc (Or.inl ((hz' c).mp h))
  have hmcast (n : ℕ) : (m n : ℕ∞) = analyticOrderAt F (z n) :=
    ENat.natCast_toNat (order_ne_top hFd hFc _)
  have hm (n : ℕ) : 0 < m n := by
    by_contra! h
    have H : analyticOrderAt F (z n) = 0 := by
      rw [← hmcast n, Nat.eq_zero_of_le_zero h, Nat.cast_zero]
    exact (hFd.analyticAt _).analyticOrderAt_eq_zero.mp H ((hz' _).mpr (mem_range_self n))
  have hdecomp (k : ℕ) : ∃ P, AnalyticAt ℂ P (z k) ∧ P (z k) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (z k), F w = (w - z k) ^ m k * P w := by
    simpa only [smul_eq_mul] using
      (hFd.analyticAt (z k)).analyticOrderAt_eq_natCast.mp (hmcast k).symm
  have hfinite (T : ℝ) : {n : ℕ | ‖z n‖ ≤ T}.Finite := by
    let U := Metric.closedBall (0 : ℂ) T
    let D := MeromorphicOn.divisor F U
    have hfin : (z ⁻¹' D.support).Finite :=
      (D.finiteSupport (isCompact_closedBall _ _)).preimage hz.injOn
    apply hfin.subset
    intro n hn
    have hu : z n ∈ U := by simpa [U, mem_closedBall_iff_norm] using hn
    change D (z n) ≠ 0
    rw [show D (z n) = MeromorphicOn.divisor F U (z n) from rfl,
      divisor_eq_multiplicity hFd hFc hu]
    exact_mod_cast (hm n).ne'
  have ha (T : ℝ) : ∃ N : ℕ, ∀ n ≥ N, T < ‖z n‖ := by
    obtain ⟨N, hN⟩ := (hfinite T).bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    by_contra! he
    have := hN he
    omega
  obtain ⟨K, hK, hcount0⟩ := count_linear hFd hFc hC hA hgrow
  have hcount (s : Finset ℕ) (r : ℝ) (hr : 1 ≤ r)
      (hs : ∀ i ∈ s, ‖z i‖ ≤ r) : ∑ i ∈ s, (m i : ℝ) ≤ K * r := by
    change ∑ i ∈ s, (OMA.P_mo_469227.multiplicity F (z i) : ℝ) ≤ K * r
    rw [← Finset.sum_image (f := fun u => (OMA.P_mo_469227.multiplicity F u : ℝ)) hz.injOn]
    apply hcount0 _ r hr
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact hs i hi
  have hsum := summable_weight hK.le (m := fun n => (m n : ℝ)) (fun n => Nat.cast_nonneg _) hcount
  obtain ⟨G, hGd, hGz, hGraw⟩ :=
    entire_replace hFd hca hcb hM hb hz ha hm hz' hdecomp hsum
  obtain ⟨D, hD, hD'⟩ := uniform_normalization hM hcb hb ha
  have hgrowth := replaced_exponential_type hK hD hM hC hA hGd hgrow
    (fun w hw h => hw ((hz' w).mp h)) hGraw hcb hb hD' hm ha hfinite hcount hsum
  have hGint := replaced_axis_integrable hD hM hGd
    (fun w hw h => hw ((hz' w).mp h)) hGraw hcb hb hD' ha hsum hFint
  refine ⟨G, ⟨?_, hGd, hgrowth, hGint⟩, Set.ext (fun x => (hGz x).symm)⟩
  · intro he
    exact hc (Or.inr ((hGz c).mp (congrFun he c)))

import OMAStatements.S_mo_333226
import Mathlib

-- Problem: mo-333226
-- Upstream: https://mathoverflow.net/questions/333226
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter Topology Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_333226.main := by
  intro a L g ha hs hL hg
  have ev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ico (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hx'
    exact ⟨le_of_lt hx', hx⟩
  have sm (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
      (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
      Summable (fun i => a i * x ^ i * f (x ^ i)) := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    apply Summable.of_norm_bounded ((hs x hx).mul_right B)
    intro i
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (ha i) (pow_nonneg hx.1 i))]
    exact mul_le_mul_of_nonneg_left (hB _ ⟨pow_nonneg hx.1 i, pow_le_one₀ hx.1 hx.2.le⟩)
      (mul_nonneg (ha i) (pow_nonneg hx.1 i))
  have poly (p : ℝ[X]) :
      Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i * eval (x ^ i) p)
        (𝓝[<] 1) (𝓝 (L * ∫ t in (0 : ℝ)..1, eval t p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [eval_add, intervalIntegral.integral_add
        (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)]
      rw [mul_add]
      apply (hp.add hq).congr'
      filter_upwards [ev] with x hx
      simp only [mul_add, Summable.tsum_add (sm _ p.continuous.continuousOn x hx)
        (sm _ q.continuous.continuousOn x hx)]
    | monomial n c =>
      have ht : Tendsto (fun x : ℝ => x ^ (n+1)) (𝓝[<] 1) (𝓝[<] 1) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
            (s := Set.Iio (1 : ℝ)) (tendsto_id.pow (n+1) :
              Tendsto (fun x : ℝ => x ^ (n+1)) (𝓝 1) (𝓝 (1 ^ (n+1)))))
        · filter_upwards [ev] with x hx
          exact pow_lt_one₀ hx.1 hx.2 (Nat.succ_ne_zero n)
      have hd : Tendsto (fun x : ℝ => ∑ i ∈ Finset.range (n+1), x ^ i)
          (𝓝[<] 1) (𝓝 ((n : ℝ)+1)) := by
        have hc : Continuous (fun x : ℝ => ∑ i ∈ Finset.range (n+1), x ^ i) := by fun_prop
        simpa using (hc.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
      simp only [eval_monomial, intervalIntegral.integral_const_mul, integral_pow,
        one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      rw [show L * (c * (1 / ((n : ℝ)+1))) = L / ((n : ℝ)+1) * c by ring]
      apply (((hL.comp ht).div hd (by positivity)).mul_const c).congr'
      filter_upwards [ev] with x hx
      have he : (1 - x ^ (n+1)) / (∑ i ∈ Finset.range (n+1), x ^ i) = 1 - x := by
        have h := geom_sum_mul x (n+1)
        have hn := (pow_lt_one₀ hx.1 hx.2 (Nat.succ_ne_zero n)).ne
        apply (div_eq_iff (show (∑ i ∈ Finset.range (n+1), x ^ i) ≠ 0 from by
          intro hz
          rw [hz, zero_mul] at h
          exact hn (sub_eq_zero.mp h.symm))).mpr
        linarith
      have eq (i : ℕ) : a i * x ^ i * (c * (x ^ i) ^ n) =
          a i * (x ^ (n+1)) ^ i * c := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (n+1), Nat.mul_add, pow_add, mul_one]
        ring
      simp only [Pi.div_apply, Function.comp_apply, eq, tsum_mul_right]
      rw [mul_div_right_comm, he, mul_assoc]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * |L| + 2)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (2 * |L| + 2) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hd
  have hi : |L * (∫ t in (0 : ℝ)..1, eval t p) - L * (∫ t in (0 : ℝ)..1, g t)| ≤
      |L| * δ := by
    rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
      (hg.intervalIntegrable_of_Icc zero_le_one), ← Real.norm_eq_abs]
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖eval t p - g t‖ ≤ δ := by
      rw [Set.uIoc_of_le zero_le_one]
      intro t ht
      exact (Real.norm_eq_abs _).trans_le (hp t ⟨ht.1.le, ht.2⟩).le
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
  filter_upwards [ev, hL.eventually (gt_mem_nhds (show L < |L| + 1 by
    linarith [le_abs_self L])), Metric.tendsto_nhds.mp (poly p) δ hd] with x hx hm ht
  have hsum := (sm _ p.continuous.continuousOn x hx).sub (sm g hg x hx)
  have hb : |(1-x) * (∑' i, a i * x ^ i * eval (x ^ i) p) -
      (1-x) * (∑' i, a i * x ^ i * g (x ^ i))| ≤
      (1-x) * (∑' i, a i * x ^ i) * δ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2.le), mul_assoc,
      ← (sm _ p.continuous.continuousOn x hx).tsum_sub (sm g hg x hx),
      ← Real.norm_eq_abs, ← tsum_mul_right]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.2.le)
    refine (norm_tsum_le_tsum_norm hsum.norm).trans
      (Summable.tsum_le_tsum ?_ hsum.norm ((hs x hx).mul_right δ))
    intro i
    have hn := mul_nonneg (ha i) (pow_nonneg hx.1 i)
    simp only [← mul_sub, norm_mul, Real.norm_of_nonneg hn, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (hp _ ⟨pow_nonneg hx.1 i, pow_le_one₀ hx.1 hx.2.le⟩).le hn
  rw [Real.dist_eq] at ht ⊢
  change (1-x) * (∑' i, a i * x ^ i) < |L| + 1 at hm
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hm.le hd.le))
  obtain ⟨h₃,h₄⟩ := abs_le.mp hi
  obtain ⟨h₅,h₆⟩ := abs_lt.mp ht
  apply abs_lt.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,he]

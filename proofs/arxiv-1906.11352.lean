import OMAStatements.S_arxiv_1906_11352

open OMA.S_arxiv_1906_11352
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_11352.main := by
  intro m hm h F v g hh hF hv hg
  have hm' : 2 * m ≠ 0 := by positivity
  let D : ℝ → ℝ := fun r => (r / (2 * m)) ^ 2 * (1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2)
  have alg : ∀ r, 2 * m < r →
      v r = (2 * m / r) ^ 2 ∧
      h r * F r ^ 2 = 1 / ((r / (2 * m)) ^ 4 - 1) ∧
      g r = ((h r) ^ 2)⁻¹ * (h r + 1 / D r) := by
    intro r hr
    have hrp : 0 < r := by linarith
    have hr' : r ≠ 0 := hrp.ne'
    have hp : 0 < h r := by
      rw [hh, sub_pos]
      exact (div_lt_iff₀ hrp).2 (by simpa using hr)
    have hd : 0 < D r := by
      unfold D
      positivity
    have hs : 0 < (1 + 2 * m / r) * (1 + (r / (2 * m)) ^ 2) := by positivity
    have fp : 0 < F r := by
      rw [hF]
      positivity
    have fs : F r ^ 2 = ((h r) ^ 2)⁻¹ * (D r)⁻¹ := by
      rw [hF, div_pow, inv_pow, mul_pow, Real.sq_sqrt hs.le]
      unfold D
      ring
    have prod : h r * D r = (r / (2 * m)) ^ 4 - 1 := by
      rw [hh]
      unfold D
      field_simp [hm', hr'] <;> ring
    have he : h r * F r ^ 2 = 1 / ((r / (2 * m)) ^ 4 - 1) := by
      rw [fs, ← prod]
      field_simp [hp.ne', hd.ne'] <;> ring
    have ge : g r = ((h r) ^ 2)⁻¹ * (h r + 1 / D r) := by
      rw [hg, fs]
      field_simp [hp.ne', hd.ne'] <;> ring
    have vp : 0 ≤ v r := by
      rw [hv]
      positivity
    have v2 : v r ^ 2 = (h r * F r ^ 2) / (1 + h r * F r ^ 2) := by
      rw [hv, div_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (by positivity)]
    have h4 : (r / (2 * m)) ^ 4 - 1 ≠ 0 := by
      rw [← prod]
      positivity
    have h4' : (r / (2 * m)) ^ 4 ≠ 0 := by positivity
    have den : 1 + 1 / ((r / (2 * m)) ^ 4 - 1) =
        (r / (2 * m)) ^ 4 / ((r / (2 * m)) ^ 4 - 1) := by
      rw [one_add_div h4, sub_add_cancel]
    have ve : v r = (2 * m / r) ^ 2 := by
      apply (sq_eq_sq₀ vp (by positivity)).1
      rw [v2, he, den]
      calc
        _ = 1 / (r / (2 * m)) ^ 4 := by rw [div_div_div_cancel_right₀ h4]
        _ = _ := by field_simp [hm', hr'] <;> ring
    exact ⟨ve, he, ge⟩
  constructor
  · intro r hr
    have hrp : 0 < r := by linarith
    have hr' : r ≠ 0 := hrp.ne'
    obtain ⟨ve, he, ge⟩ := alg r hr
    refine ⟨ve, ?_, he, ge⟩
    have dd := ((hasDerivAt_const r (2 * m)).fun_div (hasDerivAt_id' r) hr').fun_pow 2
    have dd' : HasDerivAt (fun t : ℝ => (2 * m / t) ^ 2) (-(2 / r) * v r) r := by
      apply dd.congr_deriv
      rw [ve]
      simp
      field_simp [hr'] <;> ring
    apply dd'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (alg t ht).1
  · let G : ℝ → ℝ := fun r => 1 - 2 * m / r + 1 / D r
    have hc : ContinuousAt G (2 * m) := by
      unfold G D
      fun_prop (disch := positivity)
    have hval : G (2 * m) = 1 / 4 := by
      unfold G D
      norm_num [div_self hm']
    have ht : Tendsto G (𝓝[>] (2 * m)) (𝓝 (1 / 4)) := by
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 2 * m < r := hr
    have hp : h r ≠ 0 := by
      have hrp : 0 < r := by linarith
      rw [hh]
      have : 2 * m / r < 1 := (div_lt_iff₀ hrp).2 (by simpa using hr')
      linarith
    rw [(alg r hr').2.2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp), one_mul]
    unfold G
    rw [hh]

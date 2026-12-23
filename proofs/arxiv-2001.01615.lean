-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2001_01615

-- 当前环境未提供 Lean 执行器，此源码未在本地核验。

open Filter
open scoped Topology

namespace OMA.Work

theorem sine_remainder_limit :
    Tendsto (fun x : ℝ ↦ (x - Real.sin x) / x ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  refine squeeze_zero_norm (a := fun x : ℝ ↦ |x| / 6) ?_ ?_
  · intro x
    rw [Real.norm_eq_abs, abs_div, abs_pow]
    by_cases hx : x = 0
    · simp [hx]
    · apply (div_le_iff₀ (pow_pos (abs_pos.mpr hx) 2)).2
      calc
        |x - Real.sin x| ≤ |x| ^ 3 / 6 := Real.abs_sub_sin_le x
        _ = |x| / 6 * |x| ^ 2 := by ring
  · simpa only [abs_zero, zero_div] using
      ((continuous_abs.tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds).div_const (6 : ℝ)

theorem half_ratio_limit :
    Tendsto (fun x : ℝ ↦ (x / 2) / Real.sin (x / 2))
      (𝓝[≠] 0) (𝓝 1) := by
  have hsin :
      Tendsto (fun x : ℝ ↦ Real.sin x / x)
        (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_sin (0 : ℝ)).tendsto_slope_zero
  have hhalf :
      Tendsto (fun x : ℝ ↦ x / 2)
        (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid :
          Tendsto (fun x : ℝ ↦ x) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_div] using hid.div_const (2 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 0 at hx
      change x / 2 ≠ 0
      exact div_ne_zero hx (by norm_num)
  have h := hsin.comp hhalf
  simpa only [Function.comp_def, inv_div, inv_one] using
    h.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  let D : ℝ :=
    (q - p) ^ 2 + (OMA.S_arxiv_2001_01615.topEdge a ε p) ^ 2
  have hD : 0 ≤ D :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  change
    Tendsto
      (fun θ : ℝ ↦
        (Real.sqrt D / (2 * Real.sin (θ / 2))) ^ 2 * θ / 2 -
          D / 4 * Real.cot (θ / 2))
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto
      (fun θ : ℝ ↦
        Real.sqrt D / (2 * Real.sin (θ / 2)) * θ)
      (𝓝[≠] 0) (𝓝 (Real.sqrt D))
  have hratio := OMA.Work.half_ratio_limit
  have hs :
      ∀ᶠ θ : ℝ in 𝓝[≠] 0, Real.sin (θ / 2) ≠ 0 := by
    filter_upwards
      [hratio.eventually
        (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with θ hθ
    intro h
    simpa [h] using hθ
  constructor
  · have hlim :
        Tendsto
          (fun θ : ℝ ↦
            D / 2 * ((θ - Real.sin θ) / θ ^ 2) *
              ((θ / 2) / Real.sin (θ / 2)) ^ 2)
          (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero, zero_mul, one_pow] using
        ((OMA.Work.sine_remainder_limit.const_mul (D / 2)).mul
          (hratio.pow 2))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hs] with θ hθ hsθ
    change θ ≠ 0 at hθ
    have hsin :
        Real.sin θ =
          2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      calc
        Real.sin θ = Real.sin (2 * (θ / 2)) := by
          congr 1 <;> ring
        _ = _ := Real.sin_two_mul (θ / 2)
    simp only [Real.cot_eq_cos_div_sin, div_pow, Real.sq_sqrt hD]
    rw [hsin]
    field_simp [hθ, hsθ] <;> ring
  · have hlim :
        Tendsto
          (fun θ : ℝ ↦
            Real.sqrt D * ((θ / 2) / Real.sin (θ / 2)))
          (𝓝[≠] 0) (𝓝 (Real.sqrt D)) := by
      simpa only [mul_one] using hratio.const_mul (Real.sqrt D)
    refine hlim.congr' ?_
    filter_upwards [hs] with θ hsθ
    field_simp [hsθ] <;> ring

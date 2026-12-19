import OMAStatements.S_arxiv_2003_13632
import Mathlib

open Filter
open scoped Topology
open OMA.S_arxiv_2003_13632

lemma OMA.ratio_tendsto : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) / Real.sqrt c) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun c : ℝ => (Real.exp c - 1) / c) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_exp 0).tendsto_slope
    simp only [Real.exp_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c _
    simp [slope, div_eq_inv_mul]
  have h1 : Tendsto (fun c : ℝ => (Real.exp c - 1) / c) (𝓝[>] 0) (𝓝 1) :=
    h0.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
  have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact Real.sqrt_div' _ (le_of_lt hc)

lemma OMA.s_tendsto : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hc : Continuous (fun c : ℝ => Real.sqrt (Real.exp c - 1)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have : 0 < Real.exp c - 1 := by
      have := Real.add_one_lt_exp (ne_of_gt hc); simp at hc; linarith
    exact (Real.sqrt_pos.mpr this).ne'

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main := by
  constructor
  · have ha : Tendsto (fun s : ℝ => Real.arctan s / s) (𝓝[≠] 0) (𝓝 1) := by
      have := (Real.hasDerivAt_arctan 0).tendsto_slope
      have h1 : (1 : ℝ) / (1 + 0 ^ 2) = 1 := by norm_num
      rw [h1] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c _
      simp [slope, div_eq_inv_mul, Real.arctan_zero]
    have := (ha.comp OMA.s_tendsto).mul OMA.ratio_tendsto
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have hs : Real.sqrt (Real.exp c - 1) ≠ 0 := by
      have : 0 < Real.exp c - 1 := by
        have := Real.add_one_lt_exp (ne_of_gt hc'); linarith
      exact (Real.sqrt_pos.mpr this).ne'
    have hq : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc').ne'
    simp only [Function.comp, baseAngle]
    field_simp
  · have hcont : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) + Real.sqrt (Real.exp c)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun c : ℝ => Real.sqrt (Real.exp c - 1) + Real.sqrt (Real.exp c)) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have := OMA.ratio_tendsto.mul hcont
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have hq : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc').ne'
    simp only [slitLength]
    field_simp

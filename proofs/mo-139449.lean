import OMAStatements.S_mo_139449
import Mathlib

-- Problem: mo-139449
-- Upstream: https://mathoverflow.net/questions/139449
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_139449.main := by
  suffices traces : ∀ f g₀ g₁, OMA.S_mo_139449.IsMixedSolution f g₀ g₁ →
      Tendsto (deriv (deriv g₀)) (𝓝[>] (0 : ℝ)) (𝓝 (g₀ 0)) ∧
      Tendsto (deriv (deriv g₁)) (𝓝[<] (0 : ℝ)) (𝓝 (g₁ 0)) by
    refine ⟨traces, ?_⟩
    rintro g ⟨f, hf⟩
    have h := (traces f g _ hf).2
    have hz : Tendsto (deriv (deriv (fun _ : ℝ => (1 : ℝ)))) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      simpa only [deriv_const'] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 0))
    exact zero_ne_one (tendsto_nhds_unique hz h)
  rintro f g₀ g₁ ⟨hc, -, hi, h₀, h₁⟩
  have lim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (deriv (deriv (fun x => f x t))) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 t)) := by
    obtain ⟨a, ha⟩ := (hi t ht).2
    have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hf : Tendsto (fun x => f x t) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 t)) := by
      apply (hc (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩).tendsto.comp
        (f := fun x : ℝ => (x, t))
      rw [tendsto_nhdsWithin_iff]
      constructor
      · exact hx.prodMk_nhds tendsto_const_nhds
      · filter_upwards [hx.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
          zero_lt_one)] with x h using ⟨h, ht⟩
    have hl := (ha.mul hx).add hf
    rw [mul_zero, zero_add] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hne : x ≠ 0)
    exact (congrArg (· + f x t) (div_mul_cancel₀ _ hne)).trans (sub_add_cancel _ _)
  constructor
  · rw [← h₀ 0 (by simp)]
    apply ((lim 0 (by simp)).mono_left (nhdsGT_le_nhdsNE _)).congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    have he : (fun y => f y 0) =ᶠ[𝓝 x] g₀ :=
      eventually_of_mem (Icc_mem_nhds hx.1 hx.2 : Icc (0 : ℝ) 1 ∈ 𝓝 x) h₀
    exact he.deriv.deriv_eq
  · rw [← h₁ 0 (by simp)]
    apply ((lim 1 (by simp)).mono_left (nhdsLT_le_nhdsNE _)).congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with x hx
    have he : (fun y => f y 1) =ᶠ[𝓝 x] g₁ :=
      eventually_of_mem (Icc_mem_nhds hx.1 hx.2 : Icc (-1 : ℝ) 0 ∈ 𝓝 x) h₁
    exact he.deriv.deriv_eq

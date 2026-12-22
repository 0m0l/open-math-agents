import OMAStatements.S_mo_69811
import Mathlib
open MeasureTheory Set Filter Topology OMA.S_mo_69811

theorem OMA.solution : type_of% @OMA.S_mo_69811.main := by
  intro μ _ hac hm hgap p hp hpa hc
  let f : BoundedContinuousFunction ℝ ℝ := ⟨⟨fun y => min 1 (max 0 y), by fun_prop⟩, 2, by intro a b; rw [Real.dist_eq, abs_le]; constructor <;> grind⟩
  have pre (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : p t 0 = μ := by
    ext A hA
    have h := (hp t ⟨ht.1, by linarith [ht.2]⟩).2.2 A univ hA MeasurableSet.univ
    simpa [X, ht.2] using h
  have hh := (hp 1 (by constructor <;> norm_num)).2.2 (Ioi 0) {0} measurableSet_Ioi (measurableSet_singleton _)
  have he : X 1 ⁻¹' ({0} : Set ℝ) = Iic 0 := by ext y; simp [X]
  rw [he] at hh
  have hzero : p 1 0 (Ioi 0) = 0 := by
    have hconst : ∫⁻ y in Iic (0:ℝ), p 1 (X 1 y) (Ioi 0) ∂μ = ∫⁻ _ in Iic (0:ℝ), p 1 0 (Ioi 0) ∂μ := by
      apply setLIntegral_congr_fun measurableSet_Iic
      intro y hy; simp [X, show y ≤ 0 from hy]
    rw [hconst] at hh
    simp [hm, Ioi_inter_Iic] at hh
    exact hh
  have hz : ∫ y, f y ∂p 1 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [show ∀ᵐ y ∂p 1 0, y ∉ Ioi (0:ℝ) from ae_iff.mpr (by simpa [Set.Ioi] using hzero)] with y hy
    simp [f, max_eq_left (show y ≤ 0 by simpa using hy)]
  have hpos : 0 < ∫ y, f y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => by change 0 ≤ min 1 (max 0 x); positivity) (f.integrable μ)]
    have hs : Function.support (fun y => f y) = Ioi 0 := by ext y; simp [Function.mem_support, f]; grind
    rw [hs, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), hm]; norm_num
  have hlim := (hc f 1 (by constructor <;> norm_num)).tendsto.mono_left (show 𝓝[Ico (0:ℝ) 1] 1 ≤ 𝓝[Ico 0 2] 1 from nhdsWithin_mono _ (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩))
  haveI : NeBot (𝓝[Ico (0:ℝ) 1] 1) := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]; norm_num)
  have hlim' : Tendsto (fun t => ∫ y, f y ∂p t 0) (𝓝[Ico (0:ℝ) 1] 1) (𝓝 (∫ y, f y ∂μ)) := tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; rw [pre t ht])
  linarith [tendsto_nhds_unique hlim hlim']

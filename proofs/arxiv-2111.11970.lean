import OMAStatements.S_arxiv_2111_11970
import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal symmDiff

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq V (zero_le_one' ℝ)
  refine ⟨v₀, hv₀, ?_⟩
  have hdm : ∀ v w, Measurable (OMA.S_arxiv_2111_11970.density π v w) := by
    intro v w
    unfold OMA.S_arxiv_2111_11970.density
    have : Continuous fun g => ‖inner ℂ (π g v) w‖ ^ 2 :=
      ((hcont v).inner continuous_const).norm.pow 2
    exact ENNReal.measurable_ofReal.comp this.measurable
  -- positivity
  have hpos : 0 < OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) := by
    set U : Set G := F 0 ∩ {g | (1/2:ℝ) < ‖inner ℂ (π g v₀) v₀‖ ^ 2} with hU
    have hUo : IsOpen U := (hopen 0).inter
      (isOpen_lt continuous_const (((hcont v₀).inner continuous_const).norm.pow 2))
    have h1U : (1:G) ∈ U := by
      refine ⟨hone, ?_⟩
      simp only [mem_setOf_eq, map_one, LinearIsometryEquiv.coe_one, id_eq]
      rw [inner_self_eq_norm_sq_to_K, hv₀]
      norm_num
    have hμU : 0 < μ U := hUo.measure_pos μ ⟨1, h1U⟩
    have hle : OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ U ≤
        OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) :=
      measure_mono inter_subset_left
    refine lt_of_lt_of_le ?_ hle
    unfold OMA.S_arxiv_2111_11970.mass
    rw [withDensity_apply _ hUo.measurableSet]
    calc (0:ℝ≥0∞) < ENNReal.ofReal (1/2) * μ U := by
          apply ENNReal.mul_pos _ hμU.ne'
          simp
      _ = ∫⁻ _ in U, ENNReal.ofReal (1/2) ∂μ := by rw [setLIntegral_const]
      _ ≤ _ := by
          apply setLIntegral_mono' hUo.measurableSet
          intro g hg
          unfold OMA.S_arxiv_2111_11970.density
          exact ENNReal.ofReal_le_ofReal hg.2.le
  have hmono' : ∀ v w n, OMA.S_arxiv_2111_11970.mass μ π v w (F 0) ≤
      OMA.S_arxiv_2111_11970.mass μ π v w (F n) := fun v w n =>
    measure_mono (hmono (Nat.zero_le n))
  set m0 := OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) with hm0
  have hm0top : m0 ≠ ∞ := ne_top_of_le_ne_top (hsq v₀ v₀) (measure_mono (subset_univ _))
  refine ⟨?_, ?_⟩
  · intro v w
    refine ⟨OMA.S_arxiv_2111_11970.mass μ π v w univ / m0,
      ENNReal.div_ne_top (hsq v w) hpos.ne', fun n => ?_⟩
    exact ENNReal.div_le_div (measure_mono (subset_univ _)) (hmono' v₀ v₀ n)
  · intro v w K hK ε hε
    have hfin : IsFiniteMeasure (OMA.S_arxiv_2111_11970.mass μ π v w) :=
      ⟨lt_top_iff_ne_top.2 (hsq v w)⟩
    have htail : Tendsto (fun n => OMA.S_arxiv_2111_11970.mass μ π v w (F n)ᶜ) atTop
        (nhds 0) := by
      have := tendsto_measure_iInter_atTop (μ := OMA.S_arxiv_2111_11970.mass μ π v w)
        (s := fun n => (F n)ᶜ) (fun n => (hopen n).measurableSet.compl.nullMeasurableSet)
        (fun a b hab => compl_subset_compl.2 (hmono hab)) ⟨0, measure_ne_top _ _⟩
      rw [← compl_iUnion, hcover, compl_univ, measure_empty] at this
      exact this
    have hεm : 0 < ε * m0 := ENNReal.mul_pos hε.ne' hpos.ne'
    obtain ⟨m, hm⟩ := ((tendsto_order.1 htail).2 _ hεm).exists
    have hT : IsCompact ((fun p : (G × G) × G => p.1.1 * p.2 * p.1.2⁻¹) ''
        ((K ×ˢ K) ×ˢ closure (F m))) := by
      apply IsCompact.image ((hK.prod hK).prod (hcompact m))
      fun_prop
    obtain ⟨N, hN⟩ := hT.elim_directed_cover F hopen (by
      intro x _
      have := hcover ▸ mem_univ x
      simpa using this) hmono.directed_le
    filter_upwards [eventually_ge_atTop (max N m)] with n hn a ha b hb
    have hmn : F m ⊆ F n := hmono (le_trans (le_max_right _ _) hn)
    have hNn : F N ⊆ F n := hmono (le_trans (le_max_left _ _) hn)
    have hsub : F n ∆ OMA.S_arxiv_2111_11970.shifted (F n) a b ⊆ (F m)ᶜ := by
      intro g hg hgm
      have h1 : g ∈ F n := hmn hgm
      have h2 : b * g * a⁻¹ ∈ F n := hNn (hN ⟨((b, a), g), ⟨⟨hb, ha⟩, subset_closure hgm⟩, rfl⟩)
      rcases hg with ⟨_, h⟩ | ⟨h, _⟩
      · exact h h2
      · exact ‹g ∉ F n› h1
    apply ENNReal.div_le_of_le_mul
    calc _ ≤ OMA.S_arxiv_2111_11970.mass μ π v w (F m)ᶜ := measure_mono hsub
      _ ≤ ε * m0 := hm.le
      _ ≤ _ := by gcongr; exact hmono' v₀ v₀ n

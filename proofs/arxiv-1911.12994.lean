import OMAStatements.S_arxiv_1911_12994

open scoped NNReal ENNReal
open Filter Topology

namespace OMA.Aux

lemma le_firstZero {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) (c : ℝ≥0)
    (h : ∀ t ≤ c, J (x, t) ≠ 0) : (c : ℝ≥0∞) ≤ OMA.S_arxiv_1911_12994.firstZero J x := by
  unfold OMA.S_arxiv_1911_12994.firstZero
  apply le_sInf
  rintro b ⟨t, ht, rfl⟩
  by_contra hlt
  push_neg at hlt
  exact h t (by exact_mod_cast hlt.le) ht

lemma ne_of_lt_firstZero {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) (t : ℝ≥0)
    (h : (t : ℝ≥0∞) < OMA.S_arxiv_1911_12994.firstZero J x) : J (x, t) ≠ 0 := by
  intro h0
  have : OMA.S_arxiv_1911_12994.firstZero J x ≤ t :=
    sInf_le ⟨t, h0, rfl⟩
  exact absurd h (not_lt.mpr this)

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  have pos : ∀ x, 0 < OMA.S_arxiv_1911_12994.firstZero J x := by
    intro x
    have hc : Continuous fun t : ℝ≥0 => J (x, t) := hJ.comp (by fun_prop)
    have hev : ∀ᶠ t in 𝓝 (0:ℝ≥0), J (x, t) ≠ 0 :=
      hc.continuousAt.eventually_ne (by simp [h0])
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have he : ((ε/2).toNNReal : ℝ) = ε/2 := Real.coe_toNNReal _ (by linarith)
    have key := le_firstZero J x (ε/2).toNNReal (by
      intro t ht
      apply hball
      rw [NNReal.dist_eq]
      have : (t:ℝ) ≤ ε/2 := by
        have := NNReal.coe_le_coe.mpr ht; rwa [he] at this
      have : (0:ℝ) ≤ t := t.2
      simp only [NNReal.coe_zero, sub_zero]
      rw [abs_of_nonneg this]; linarith)
    refine lt_of_lt_of_le ?_ key
    have : (0:ℝ≥0) < (ε/2).toNNReal := Real.toNNReal_pos.mpr (by linarith)
    exact_mod_cast this
  have lsc : LowerSemicontinuous (OMA.S_arxiv_1911_12994.firstZero J) := by
    intro x y hy
    obtain ⟨c, hyc, hcf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy
    have hK : IsCompact (Set.Icc (0:ℝ≥0) c) := isCompact_Icc
    have hev : ∀ᶠ x' in 𝓝 x, ∀ t ∈ Set.Icc (0:ℝ≥0) c, J (x', t) ≠ 0 := by
      apply hK.eventually_forall_of_forall_eventually
      intro t ht
      have hne : J (x, t) ≠ 0 :=
        ne_of_lt_firstZero J x t (lt_of_le_of_lt (by exact_mod_cast ht.2) hcf)
      exact hJ.continuousAt.eventually_ne hne
    filter_upwards [hev] with x' hx'
    exact lt_of_lt_of_le hyc (le_firstZero J x' c (fun t ht => hx' t ⟨t.2, ht⟩))
  refine ⟨pos, lsc, ?_⟩
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨a, haK, hmin⟩ := (lsc.lowerSemicontinuousOn K).exists_isMinOn hne hK
  obtain ⟨c, hc0, hca⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos a)
  refine ⟨c, by exact_mod_cast hc0, fun x hx => ?_⟩
  exact hca.le.trans (hmin hx)

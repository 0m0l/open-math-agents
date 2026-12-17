import OMAStatements.S_arxiv_2502_17616
import Mathlib

open OMA.S_arxiv_2502_17616

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17616.main := by
  intro K hK a ha f hf
  exfalso
  obtain ⟨γ, α, C, hα, hα1, hC, hinj, himg, hdiff, hne, hhol⟩ := hK
  obtain ⟨hbij, hfd, hfc, hf0, hfd0⟩ := hf
  set B : ℝ := ‖derivWithin γ (Set.Icc 0 1) 0‖ + C with hBdef
  have hB : 0 ≤ B := by positivity
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖derivWithin γ (Set.Icc 0 1) t‖₊ ≤ B.toNNReal := by
    intro t ht
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal B hB]
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    have h1 := hhol t ht 0 h0
    have h2 : |t - 0| ^ α ≤ 1 := by
      apply Real.rpow_le_one (abs_nonneg _) _ hα.le
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    have h3 : C * |t - 0| ^ α ≤ C := by
      calc C * |t - 0| ^ α ≤ C * 1 := mul_le_mul_of_nonneg_left h2 hC
        _ = C := mul_one C
    have h4 := norm_le_norm_add_norm_sub' (derivWithin γ (Set.Icc 0 1) t)
      (derivWithin γ (Set.Icc 0 1) 0)
    rw [hBdef]
    linarith
  have hlip : LipschitzOnWith B.toNNReal γ (Set.Icc 0 1) :=
    Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc 0 1)
      (fun x hx => (hdiff x hx).hasDerivWithinAt) hbound
  have hdim : dimH K ≤ 1 := by
    rw [← himg]
    exact (hlip.dimH_image_le).trans
      ((dimH_mono (Set.subset_univ _)).trans (le_of_eq Real.dimH_univ))
  have hnhds : K ∉ nhds a := by
    intro h
    have h2 := Real.dimH_of_mem_nhds h
    rw [Complex.finrank_real_complex] at h2
    rw [h2] at hdim
    norm_num at hdim
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hfc
  have hM1 : (0 : ℝ) < |M| + 1 := by positivity
  have hr : (0 : ℝ) < (|M| + 1)⁻¹ := inv_pos.mpr hM1
  have hnsub : ¬ Metric.ball a (|M| + 1)⁻¹ ⊆ K := by
    intro h
    exact hnhds (Filter.mem_of_superset (Metric.ball_mem_nhds a hr) h)
  obtain ⟨z, hz, hzK⟩ := Set.not_subset.mp hnsub
  have hza : z ≠ a := by
    intro h
    exact hzK (h ▸ ha)
  have hmem : (z - a)⁻¹ ∈ insert 0 ((fun z : ℂ => (z - a)⁻¹) '' Kᶜ) :=
    Set.mem_insert_of_mem _ ⟨z, hzK, rfl⟩
  obtain ⟨x, hx, hfx⟩ := hbij.surjOn hmem
  have hx' : x ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hx
  have h5 := hM x hx'
  rw [hfx, norm_inv] at h5
  have h6 : ‖z - a‖ < (|M| + 1)⁻¹ := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hz
  have h7 : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have h8 : |M| + 1 < ‖z - a‖⁻¹ := (lt_inv_comm₀ h7 hM1).mp h6
  have h9 := le_abs_self M
  linarith

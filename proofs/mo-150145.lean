import OMAStatements.S_mo_150145

open OMA.S_mo_150145
open Set Metric

private lemma continuous_quadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun z : State n => B M z z) := by
  unfold B
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

private lemma hasDerivAt_quadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ → State n} {v : State n} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => B M (x s) (x s)) (B M v (x t) + B M (x t) v) t := by
  have hsum : HasDerivAt (fun s => ∑ i, ∑ j, x s i * M i j * x s j)
      (∑ i, ∑ j, (v i * M i j * x t j + x t i * M i j * v j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((h i).mul_const (M i j)).mul (h j)
  simpa only [B, Finset.sum_add_distrib] using hsum

theorem OMA.solution : type_of% @OMA.S_mo_150145.main := by
  intro n hn M A R hR _ hpos hneg ε hε
  let r := min R ε
  have hr : 0 < r := lt_min hR hε
  let V := fun z : State n => B M z z
  have hV : Continuous V := continuous_quadratic M
  have hV0 : V 0 = 0 := by simp [V, B]
  -- The minimum of the quadratic form on the sphere is a positive barrier.
  obtain ⟨z, hz, hzmin⟩ := (isCompact_sphere (0 : State n) r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hV.continuousOn
  have hz0 : z ≠ 0 := by
    intro heq
    have h := mem_sphere_zero_iff_norm.mp hz
    rw [heq, norm_zero] at h
    exact hr.ne h
  have hzpos : 0 < V z := hpos z hz0
  have hU : IsOpen (V ⁻¹' Iio (V z)) := isOpen_Iio.preimage hV
  have h0U : (0 : State n) ∈ V ⁻¹' Iio (V z) := by simpa [hV0] using hzpos
  obtain ⟨d, hd, hdV⟩ := Metric.isOpen_iff.mp hU 0 h0U
  refine ⟨min d r, lt_min hd hr, ?_⟩
  intro T x hT hx hx' hx0
  have hstart : ‖x 0‖ < r := hx0.trans_le (min_le_right _ _)
  have hsmall : V (x 0) < V z := hdV (mem_ball_zero_iff.mpr (hx0.trans_le (min_le_left d r)))
  by_contra! hlarge
  -- Up to the first exit, the trajectory stays in the region of nonpositive derivative.
  let S := Icc 0 T ∩ (fun t => ‖x t‖) ⁻¹' Ici r
  have hclosed : IsClosed S := hx.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨τ, hτ⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
    ⟨T, right_mem_Icc.mpr hT, (min_le_right R ε).trans hlarge⟩
  have hτmem : τ ∈ Icc 0 T := hτ.1.1
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτmem.2
  obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hτmem.1 (hx.norm.mono hsub)
    (show r ∈ Icc ‖x 0‖ ‖x τ‖ from ⟨hstart.le, hτ.1.2⟩)
  have hst : τ ≤ s := hτ.2 ⟨hsub hs, hsr.ge⟩
  have heq : s = τ := le_antisymm hs.2 hst
  have hτsphere : x τ ∈ sphere (0 : State n) r :=
    mem_sphere_zero_iff_norm.mpr (heq ▸ hsr)
  let D := fun t => B M ((A (x t)).mulVec (x t)) (x t) + B M (x t) ((A (x t)).mulVec (x t))
  have hanti : AntitoneOn (fun t => V (x t)) (Icc 0 τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Icc 0 τ)
      (hV.comp_continuousOn (hx.mono hsub)) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hasDerivAt_quadratic M (hx' t ⟨ht.1, ht.2.trans_le hτmem.2⟩)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have hnorm : ‖x t‖ < r := lt_of_not_ge fun h =>
        (not_le_of_gt ht.2) (hτ.2 ⟨⟨ht.1.le, ht.2.le.trans hτmem.2⟩, h⟩)
      by_cases h : x t = 0
      · simp [D, h, B]
      · exact (hneg (x t) (hnorm.trans_le (min_le_left R ε)) (x t) h).le
  have hend := hanti (left_mem_Icc.mpr hτmem.1) (right_mem_Icc.mpr hτmem.1) hτmem.1
  exact (not_lt_of_ge ((hzmin hτsphere).trans hend)) hsmall

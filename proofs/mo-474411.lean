import OMAStatements.S_mo_474411

open MeasureTheory Set intervalIntegral OMA.S_mo_474411
open scoped Topology Interval

theorem OMA.solution : type_of% @OMA.S_mo_474411.main := by
  intro g x hg
  let G (t : ℝ) := ∫ s in 0..t, g s
  have hG (t : ℝ) : HasDerivAt G (g t) t :=
    integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  constructor
  · rintro ⟨hx, ⟨M,hM⟩, heq⟩
    have hxi : IntegrableOn x (Ioc 0 1) := by
      apply IntegrableOn.of_bound measure_Ioc_lt_top (hx.aestronglyMeasurable measurableSet_Ioc) M
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa [Real.norm_eq_abs] using hM t ht
    let F (t : ℝ) := ∫ s in 0..t, x s
    have hFc : ContinuousOn F (Icc 0 1) := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hxi
      simpa only [uIcc_of_le zero_le_one] using
        continuousOn_primitive_interval' hi (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
    let H (t : ℝ) := F t / t - G t
    have hHc : ContinuousOn H (Ioc 0 1) :=
      ((hFc.mono Ioc_subset_Icc_self).div continuousOn_id (fun _ ht => ht.1.ne')).sub hGc.continuousOn
    have hH (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt H 0 t := by
      have hInt : IntervalIntegrable x volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
          (hxi.mono_set (Ioc_subset_Ioc_right ht.2.le))
      have hco : ContinuousOn x (Ioo 0 1) := hx.mono Ioo_subset_Ioc_self
      have hF : HasDerivAt F (x t) t :=
        integral_hasDerivAt_right hInt
          (hco.stronglyMeasurableAtFilter isOpen_Ioo _ ht)
          (hco.continuousAt (isOpen_Ioo.mem_nhds ht))
      have ht0 := ht.1.ne'
      have he : x t = t * g t + F t / t := by
        have hf := heq t ⟨ht.1, ht.2.le⟩
        change x t - F t / t = t * g t at hf
        linarith
      have hd : HasDerivAt H ((x t * t - F t * 1) / t ^ 2 - g t) t :=
        (hF.div (hasDerivAt_id t) ht0).sub (hG t)
      have hv : (x t * t - F t * 1) / t ^ 2 - g t = 0 := by
        rw [he]
        field_simp
        ring
      rwa [hv] at hd
    refine ⟨H 1, fun t ht => ?_⟩
    have hconst : H t = H 1 := by
      have hh : (∫ s in t..1, (0 : ℝ)) = H 1 - H t :=
        integral_eq_sub_of_hasDerivAt_of_le ht.2
          (hHc.mono (fun _ h => ⟨ht.1.trans_le h.1, h.2⟩))
          (fun q h => hH q ⟨ht.1.trans h.1, h.2⟩) (intervalIntegrable_const : _)
      simp at hh
      linarith
    have hx' := heq t ht
    change x t - F t / t = t * g t at hx'
    change F t / t - G t = H 1 at hconst
    linarith
  · rintro ⟨b,hb⟩
    let y (t : ℝ) := t * g t + G t + b
    have hy : Continuous y := ((continuous_id.mul hg).add hGc).add continuous_const
    have he : EqOn x y (Ioc 0 1) := hb
    refine ⟨hy.continuousOn.congr he, ?_, ?_⟩
    · obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun t => |y t|)
        (hy.abs.continuousOn : ContinuousOn (fun t => |y t|) (Icc 0 1))
      exact ⟨M, fun t ht => by rw [he ht]; exact hM (mem_image_of_mem _ ⟨ht.1.le, ht.2⟩)⟩
    · intro t ht
      let H (r : ℝ) := r * (G r + b)
      have hHd (r : ℝ) : HasDerivAt H (y r) r := by
        have hd : HasDerivAt H (1 * (G r + b) + r * g r) r :=
          (hasDerivAt_id r).mul ((hG r).add_const b)
        convert hd using 1
        dsimp [y]
        ring
      have hInt : (∫ s in 0..t, x s) = H t := by
        have hxy : (∫ s in 0..t, x s) = ∫ s in 0..t, y s :=
          integral_congr_uIoo (by
            rw [uIoo_of_le ht.1.le]
            exact he.mono (show Ioo 0 t ⊆ Ioc 0 1 from
              fun _ h => ⟨h.1, h.2.le.trans ht.2⟩))
        rw [hxy, integral_eq_sub_of_hasDerivAt (fun r _ => hHd r) (hy.intervalIntegrable _ _)]
        change H t - (0 : ℝ) * (G 0 + b) = H t
        ring
      change x t - (∫ s in 0..t, x s) / t = t * g t
      rw [hInt, he ht]
      change y t - (t * (G t+b))/t = t*g t
      have ht0 : t ≠ 0 := ht.1.ne'
      rw [mul_div_cancel_left₀ _ ht0]
      dsimp [y]
      ring

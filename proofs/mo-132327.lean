import OMAStatements.S_mo_132327
import Mathlib

-- Credit: @pankajarm

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Manifold

namespace OMA.P132327

theorem hv (d : ℕ) : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ A : Set (EuclideanSpace ℝ (Fin d)),
    (μH[d] : Measure (EuclideanSpace ℝ (Fin d))) A = (c : ℝ≥0∞)⁻¹ * volume A := by
  refine ⟨Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d],
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d, fun A => ?_⟩
  have h := EuclideanSpace.euclideanHausdorffMeasure_eq_volume d
  rw [Measure.euclideanHausdorffMeasure_def] at h
  have h2 : (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] •
      (μH[d] : Measure (EuclideanSpace ℝ (Fin d)))) A = volume A := by rw [h]
  rw [← h2, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simpa using Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d)
      ENNReal.coe_ne_top, one_mul]

variable {d : ℕ} [NeZero d] {S : Set (EuclideanSpace ℝ (Fin (d+1)))}
  [ChartedSpace (EuclideanHalfSpace d) S]

theorem loc (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d+1))) 1
      (Subtype.val : S → EuclideanSpace ℝ (Fin (d+1)))) (x : S) :
    ∃ K : ℝ≥0, ∃ T : Set (EuclideanSpace ℝ (Fin d)),
      T ⊆ Metric.closedBall (extChartAt (𝓡∂ d) x x) 1 ∧
      LipschitzOnWith K (Subtype.val ∘ (extChartAt (𝓡∂ d) x).symm) T ∧
      (extChartAt (𝓡∂ d) x).source ∩ extChartAt (𝓡∂ d) x ⁻¹' T ∈ 𝓝 x := by
  have h := (contMDiffAt_iff.1 (hemb x)).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
  obtain ⟨K, t, ht, hK⟩ := h.exists_lipschitzOnWith (𝓡∂ d).convex_range
  refine ⟨K, t ∩ Metric.closedBall (extChartAt (𝓡∂ d) x x) 1, inter_subset_right,
    hK.mono inter_subset_left, ?_⟩
  refine inter_mem (extChartAt_source_mem_nhds x) (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) ?_)
  exact inter_mem ht (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ one_pos))

theorem bdry_chart {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S] (hl : 1 ≤ l) (x y : S)
    (hy : y ∈ (extChartAt (𝓡∂ d) x).source) (hb : (𝓡∂ d).IsBoundaryPoint y) :
    (extChartAt (𝓡∂ d) x y) 0 = 0 := by
  by_contra hne
  have hn : l ≠ 0 := by
    rintro rfl
    exact absurd hl (by simp)
  have hrange : extChartAt (𝓡∂ d) x y ∈ range (𝓡∂ d) := mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at hrange
  have hpos : 0 < (extChartAt (𝓡∂ d) x y) 0 := lt_of_le_of_ne hrange (Ne.symm hne)
  have hint : extChartAt (𝓡∂ d) x y ∈ interior (range (𝓡∂ d)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact hpos
  have hsrc : y ∈ (chartAt (EuclideanHalfSpace d) x).source := by
    simpa [extChartAt_source] using hy
  have : (𝓡∂ d).IsInteriorPoint y := by
    rw [(𝓡∂ d).isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas _ x) hsrc]
    exact (chartAt _ x).mem_interior_extend_target ((chartAt _ x).map_source hsrc) hint
  exact ((𝓡∂ d).isInteriorPoint_iff_not_isBoundaryPoint y).1 this hb

theorem hyper_null : volume {w : EuclideanSpace ℝ (Fin d) | w 0 = 0} = 0 := by
  have : {w : EuclideanSpace ℝ (Fin d) | w 0 = 0} =
      SetLike.coe (LinearMap.ker (ContinuousLinearMap.toLinearMap (EuclideanSpace.proj (0 : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) := by
    ext w; simp
  rw [this]
  apply Measure.addHaar_submodule
  intro h
  have h1 : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈
      LinearMap.ker (ContinuousLinearMap.toLinearMap (EuclideanSpace.proj (0 : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := by
    rw [h]; trivial
  simp at h1

theorem loc_fin {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S] (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d+1))) 1
      (Subtype.val : S → EuclideanSpace ℝ (Fin (d+1)))) (x : S) :
    ∃ N ∈ 𝓝 x, (μH[d] : Measure S) N < ⊤ ∧
      (μH[d] : Measure S) (N ∩ (𝓡∂ d).boundary S) = 0 := by
  obtain ⟨K, T, hT, hLip, hN⟩ := loc hemb x
  obtain ⟨c, hc, hvol⟩ := hv d
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have himg : ∀ B : Set S, (μH[d] : Measure S) B =
      (μH[d] : Measure (EuclideanSpace ℝ (Fin (d+1)))) (Subtype.val '' B) := fun B =>
    (isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd0) B).symm
  refine ⟨_, hN, ?_, ?_⟩
  · rw [himg]
    calc (μH[d] : Measure (EuclideanSpace ℝ (Fin (d+1))))
          (Subtype.val '' ((extChartAt (𝓡∂ d) x).source ∩ extChartAt (𝓡∂ d) x ⁻¹' T))
        ≤ μH[d] ((Subtype.val ∘ (extChartAt (𝓡∂ d) x).symm) '' T) := by
          apply measure_mono
          rintro _ ⟨y, ⟨hys, hyT⟩, rfl⟩
          refine ⟨_, hyT, ?_⟩
          show ((extChartAt (𝓡∂ d) x).symm (extChartAt (𝓡∂ d) x y)).val = y.val
          rw [(extChartAt (𝓡∂ d) x).left_inv hys]
      _ ≤ (K : ℝ≥0∞) ^ (d : ℝ) * μH[d] T := hLip.hausdorffMeasure_image_le hd0
      _ < ⊤ := by
          refine ENNReal.mul_lt_top (by simp) ?_
          refine lt_of_le_of_lt (measure_mono hT) ?_
          rw [hvol]
          exact ENNReal.mul_lt_top (by simpa [pos_iff_ne_zero] using hc) measure_closedBall_lt_top
  · rw [himg]
    refine le_antisymm ?_ bot_le
    calc (μH[d] : Measure (EuclideanSpace ℝ (Fin (d+1))))
          (Subtype.val '' (((extChartAt (𝓡∂ d) x).source ∩ extChartAt (𝓡∂ d) x ⁻¹' T) ∩
            (𝓡∂ d).boundary S))
        ≤ μH[d] ((Subtype.val ∘ (extChartAt (𝓡∂ d) x).symm) ''
            (T ∩ {w : EuclideanSpace ℝ (Fin d) | w 0 = 0})) := by
          apply measure_mono
          rintro _ ⟨y, ⟨⟨hys, hyT⟩, hyb⟩, rfl⟩
          refine ⟨_, ⟨hyT, bdry_chart hl x y hys hyb⟩, ?_⟩
          show ((extChartAt (𝓡∂ d) x).symm (extChartAt (𝓡∂ d) x y)).val = y.val
          rw [(extChartAt (𝓡∂ d) x).left_inv hys]
      _ ≤ (K : ℝ≥0∞) ^ (d : ℝ) * μH[d] (T ∩ {w : EuclideanSpace ℝ (Fin d) | w 0 = 0}) :=
          (hLip.mono inter_subset_left).hausdorffMeasure_image_le hd0
      _ ≤ 0 := by
          rw [hvol, measure_mono_null inter_subset_right hyper_null]; simp

end OMA.P132327

namespace OMA.P132327

variable {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin (d+1)))}

theorem c1_cont {g : S → ℝ}
    (hg : ∀ x : S, ∃ F : EuclideanSpace ℝ (Fin (d+1)) → ℝ, ContDiff ℝ 1 F ∧
      (F ∘ Subtype.val) =ᶠ[𝓝 x] g) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨F, hF, he⟩ := hg x
  exact ((hF.continuous.comp continuous_subtype_val).continuousAt).congr he

theorem c1_lip {g : S → ℝ}
    (hg : ∀ x : S, ∃ F : EuclideanSpace ℝ (Fin (d+1)) → ℝ, ContDiff ℝ 1 F ∧
      (F ∘ Subtype.val) =ᶠ[𝓝 x] g) (x : S) :
    ∃ K : ℝ≥0, ∃ V ∈ 𝓝 x, LipschitzOnWith K g V := by
  obtain ⟨F, hF, he⟩ := hg x
  obtain ⟨K, t, ht, hK⟩ := (hF.contDiffAt (x := x.val)).exists_lipschitzOnWith
  refine ⟨K, Subtype.val ⁻¹' t ∩ {y | F y.val = g y},
    inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds ht) he, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  have h1 : g y = F y.val := hy.2.symm
  have h2 : g z = F z.val := hz.2.symm
  rw [h1, h2, Subtype.dist_eq]
  exact hK.dist_le_mul _ hy.1 _ hz.1

theorem c1_H1 {μ : Measure S} [IsFiniteMeasureOnCompacts μ] {U : Set S} (g : S → ℝ)
    (hg : OMA.S_mo_132327.C1Test U g) : OMA.S_mo_132327.H1 μ g := by
  obtain ⟨hcs, -, hloc⟩ := hg
  have hc := c1_cont hloc
  have hmem : MemLp g 2 μ := hc.memLp_of_hasCompactSupport hcs
  choose K V hV hK using c1_lip hloc
  obtain ⟨t, -, ht⟩ := hcs.isCompact.elim_nhds_subcover (fun x => interior (V x))
    (fun x _ => interior_mem_nhds.2 (hV x))
  set Km : ℝ≥0 := t.sup K with hKm
  classical
  let b : S → ℝ≥0 := fun x => if x ∈ tsupport g then Km else 0
  have hb : (fun x => (b x : ℝ)) = (tsupport g).indicator (fun _ => (Km : ℝ)) := by
    funext x
    by_cases hx : x ∈ tsupport g <;> simp [b, hx, Set.indicator]
  have hbm : MemLp (fun x => (b x : ℝ)) 2 μ := by
    rw [hb]
    exact memLp_indicator_const 2 (isClosed_tsupport g).measurableSet _
      (Or.inr hcs.isCompact.measure_lt_top.ne)
  refine ⟨hmem, eLpNorm (fun x => (b x : ℝ)) 2 μ, hbm.eLpNorm_lt_top, fun ε hε => ?_⟩
  refine ⟨g, b, hmem, ?_, hbm, le_rfl, by simpa using hε⟩
  intro x
  by_cases hx : x ∈ tsupport g
  · have := ht hx
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, hxi⟩ := this
    refine ⟨interior (V i), isOpen_interior.mem_nhds hxi, ?_⟩
    have hle : K i ≤ b x := by
      simp only [b, hx, if_true]
      exact Finset.le_sup hi
    exact ((hK i).mono interior_subset).weaken hle
  · refine ⟨(tsupport g)ᶜ, (isClosed_tsupport g).isOpen_compl.mem_nhds hx, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hz]
    simp only [dist_self]
    positivity

end OMA.P132327

namespace OMA.P132327

variable {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin (d+1)))}

theorem c1_add {U : Set S} {f g : S → ℝ} (hf : OMA.S_mo_132327.C1Test U f)
    (hg : OMA.S_mo_132327.C1Test U g) : OMA.S_mo_132327.C1Test U (f + g) := by
  refine ⟨hf.1.add hg.1, (tsupport_add f g).trans (union_subset hf.2.1 hg.2.1), fun x => ?_⟩
  obtain ⟨F, hF, he⟩ := hf.2.2 x
  obtain ⟨G, hG, hge⟩ := hg.2.2 x
  exact ⟨F + G, hF.add hG, he.add hge⟩

theorem urysohn_piece [LocallyCompactSpace S] {U K V : Set S} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) (hVU : V ⊆ U) (c : ℝ) :
    ∃ g : S → ℝ, OMA.S_mo_132327.C1Test U g ∧ ∃ φ : S → ℝ, (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, g x = c * φ x) ∧ (∀ x ∈ K, φ x = 1) ∧ (∀ x ∉ V, φ x = 0) := by
  obtain ⟨W, hWo, hKW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.1 hWo
  have ht0 : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hd : Disjoint W'ᶜ (Subtype.val '' K) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    exact hx (hKW hy)
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := 1)
    𝓘(ℝ, EuclideanSpace ℝ (Fin (d+1))) hW'o.isClosed_compl ht0 hd
  have hG : ContDiff ℝ 1 (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ) := f.contMDiff.contDiff
  have hz : ∀ x : S, x ∉ Subtype.val ⁻¹' W' → f x.val = 0 := fun x hx => hf0 hx
  let g : S → ℝ := fun x => c * f x.val
  have hsupp : Function.support g ⊆ Subtype.val ⁻¹' W' := by
    intro x hx
    by_contra h
    exact hx (by simp [g, hz x h])
  have hts : tsupport g ⊆ closure (Subtype.val ⁻¹' W') := closure_mono hsupp
  refine ⟨g, ⟨IsCompact.of_isClosed_subset hWc (isClosed_tsupport _) hts,
    hts.trans (hWV.trans hVU), fun x => ⟨fun y => c * f y, contDiff_const.mul hG,
      EventuallyEq.rfl⟩⟩, fun x => f x.val, fun x => hf01 _, fun x => rfl, fun x hx => ?_,
      fun x hx => ?_⟩
  · simpa using hf1 (mem_image_of_mem Subtype.val hx)
  · exact hz x fun h => hx (hWV (subset_closure h))

theorem approx_ind [LocallyCompactSpace S] {μ : Measure S} [μ.Regular] {U : Set S}
    (hU : IsOpen U) (hbd : μ Uᶜ = 0) (c : ℝ) {s : Set S} (hs : MeasurableSet s)
    (hμs : μ s < ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : S → ℝ, eLpNorm (g - s.indicator fun _ => c) 2 μ ≤ ε ∧
      OMA.S_mo_132327.C1Test U g := by
  have ht : Tendsto (fun t : ℝ≥0∞ => ‖c‖ₑ * t ^ (1 / (2 : ℝ≥0∞).toReal)) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ≥0∞ => t ^ (1 / (2 : ℝ≥0∞).toReal)) (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    have := ENNReal.Tendsto.const_mul h1 (Or.inr enorm_ne_top) (a := ‖c‖ₑ)
    rwa [mul_zero] at this
  obtain ⟨η, hη, hηε⟩ := ENNReal.nhds_zero_basis.eventually_iff.1
    (ht.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε)))
  have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη.ne').ne'
  obtain ⟨K, hKs', hKc, hK⟩ := (hs.inter hU.measurableSet).exists_isCompact_sdiff_lt
    (ne_top_of_le_ne_top hμs.ne (measure_mono inter_subset_left)) hη2
  obtain ⟨V, hsV, hVo, -, hV⟩ := hs.exists_isOpen_sdiff_lt hμs.ne hη2
  obtain ⟨g, hgC, φ, hφ01, hgφ, hφK, hφV⟩ := urysohn_piece (U := U) hKc (hVo.inter hU)
    (subset_inter (hKs'.trans (inter_subset_left.trans hsV)) (hKs'.trans inter_subset_right))
    inter_subset_right c
  refine ⟨g, ?_, hgC⟩
  have hA : μ (V \ K) < η := by
    calc μ (V \ K) ≤ μ (V \ s) + μ (s \ U) + μ ((s ∩ U) \ K) := by
          refine (measure_mono ?_).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
          rintro x ⟨hxV, hxK⟩
          by_cases hxs : x ∈ s
          · by_cases hxU : x ∈ U
            · exact Or.inr ⟨⟨hxs, hxU⟩, hxK⟩
            · exact Or.inl (Or.inr ⟨hxs, hxU⟩)
          · exact Or.inl (Or.inl ⟨hxV, hxs⟩)
      _ = μ (V \ s) + μ ((s ∩ U) \ K) := by
          rw [measure_mono_null (show s \ U ⊆ Uᶜ from fun x hx => hx.2) hbd, add_zero]
      _ < η / 2 + η / 2 := ENNReal.add_lt_add hV hK
      _ = η := ENNReal.add_halves η
  calc eLpNorm (g - s.indicator fun _ => c) 2 μ
      ≤ eLpNorm ((V \ K).indicator fun _ => c) 2 μ := by
        refine eLpNorm_mono fun x => ?_
        by_cases hxK : x ∈ K
        · have hxs : x ∈ s := (hKs' hxK).1
          simp [hgφ, hφK x hxK, hxs]
        · by_cases hxV : x ∈ V
          · have hm : x ∈ V \ K := ⟨hxV, hxK⟩
            rw [Set.indicator_of_mem hm]
            have h01 := hφ01 x
            by_cases hxs : x ∈ s
            · simp only [Pi.sub_apply, Set.indicator_of_mem hxs, hgφ, Real.norm_eq_abs]
              rw [show c * φ x - c = c * (φ x - 1) by ring, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (abs_le.2 ⟨by linarith [h01.1], by linarith [h01.2]⟩)
            · simp only [Pi.sub_apply, Set.indicator_of_notMem hxs, hgφ, Real.norm_eq_abs,
                sub_zero, abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (abs_le.2 ⟨by linarith [h01.1], by linarith [h01.2]⟩)
          · have hxs : x ∉ s := fun h => hxV (hsV h)
            simp [hgφ, hφV x (fun h => hxV h.1), hxs]
    _ = ‖c‖ₑ * μ (V \ K) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_indicator_const (hVo.measurableSet.diff hKc.isClosed.measurableSet)
          two_ne_zero ENNReal.ofNat_ne_top
    _ ≤ ε := (hηε hA).le

theorem density [LocallyCompactSpace S] {μ : Measure S} [μ.Regular] {U : Set S}
    (hU : IsOpen U) (hbd : μ Uᶜ = 0) (f : S → ℝ) (hf : MemLp f 2 μ) (ε : ℝ≥0∞)
    (hε : 0 < ε) : ∃ g, OMA.S_mo_132327.C1Test U g ∧ eLpNorm (f - g) 2 μ < ε := by
  have hε' : min (ε / 2) 1 ≠ 0 := by
    simp [hε.ne']
  obtain ⟨g, hg, hP⟩ := hf.induction_dense ENNReal.ofNat_ne_top
    (fun g => OMA.S_mo_132327.C1Test U g)
    (by
      intro c s hs hμs η hη
      exact approx_ind hU hbd c hs hμs hη)
    (fun f g hf hg => c1_add hf hg)
    (fun f hf => (c1_cont hf.2.2).aestronglyMeasurable) hε'
  refine ⟨g, hP, lt_of_le_of_lt hg ?_⟩
  by_cases htop : ε = ⊤
  · subst htop
    exact lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  · exact lt_of_le_of_lt (min_le_left _ _) (ENNReal.half_lt_self hε.ne' htop)

end OMA.P132327

theorem OMA.solution : type_of% @OMA.S_mo_132327.main := by
  intro d _ S _ l _ hl hemb _himm μ U
  have hemb1 : ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d+1))) 1
      (Subtype.val : S → EuclideanSpace ℝ (Fin (d+1))) := hemb.of_le hl
  have hn : l ≠ 0 := by
    rintro rfl
    exact absurd hl (by simp)
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x => by
      obtain ⟨N, hN, h1, -⟩ := OMA.P132327.loc_fin hl hemb1 x
      exact ⟨N, hN, h1⟩⟩
  have hb : μ ((𝓡∂ d).boundary S) = 0 := by
    refine measure_null_of_locally_null _ fun x _ => ?_
    obtain ⟨N, hN, -, h2⟩ := OMA.P132327.loc_fin hl hemb1 x
    exact ⟨(𝓡∂ d).boundary S ∩ N, inter_mem_nhdsWithin _ hN, by rw [inter_comm]; exact h2⟩
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ d)
  have hU : IsOpen U := (𝓡∂ d).isOpen_interior hn
  have hbd : μ Uᶜ = 0 := by
    show μ ((𝓡∂ d).interior S)ᶜ = 0
    rw [(𝓡∂ d).compl_interior]
    exact hb
  refine ⟨hb, fun g hg => OMA.P132327.c1_H1 g hg, fun f hf ε hε => ?_⟩
  obtain ⟨g, hg, hlt⟩ := OMA.P132327.density hU hbd f hf ε hε
  exact ⟨g, hg, OMA.P132327.c1_H1 g hg, hlt⟩

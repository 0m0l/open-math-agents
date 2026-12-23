import OMAStatements.S_mo_513832
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_513832

private noncomputable def graphPoint (g : ℝ → ℝ) (t : ℝ) : Plane :=
  EuclideanSpace.single 0 t + EuclideanSpace.single 1 (g t)

private theorem graphPoint_first (g : ℝ → ℝ) (t : ℝ) : graphPoint g t 0 = t := by
  simp [graphPoint, PiLp.add_apply]

private theorem graphPoint_second (g : ℝ → ℝ) (t : ℝ) : graphPoint g t 1 = g t := by
  simp [graphPoint, PiLp.add_apply]

private theorem coordinate_isometry (i : Fin 2) :
    Isometry (EuclideanSpace.single i : ℝ → Plane) :=
  Isometry.of_dist_eq fun s t => PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ) i s t

private theorem boundary_length_lt_top {Ω : Set Plane} (hbounded : Bornology.IsBounded Ω)
    (hsmooth : HasSmoothBoundary Ω) : (μH[1] : Measure Plane) (frontier Ω) < ∞ := by
  have hcompact : IsCompact (frontier Ω) :=
    hbounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  apply hcompact.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨U, e, a, b, g, hU, hxU, hg, hcoord, _, hboundary⟩ := hsmooth x hx
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith (by simp) (convex_Icc a b) isCompact_Icc
  have hgraph : LipschitzOnWith (1 + K) (graphPoint g) (Icc a b) := by
    intro s hs t ht
    calc
      edist (graphPoint g s) (graphPoint g t) ≤ edist s t + edist (g s) (g t) := by
        simpa [graphPoint] using
          edist_add_add_le (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) s)
            (EuclideanSpace.single 1 (g s)) (EuclideanSpace.single 0 t)
            (EuclideanSpace.single 1 (g t))
      _ ≤ edist s t + K * edist s t := add_le_add le_rfl (hK hs ht)
      _ = ↑(1 + K) * edist s t := by rw [ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul]
  refine ⟨frontier Ω ∩ U, inter_mem_nhdsWithin _ (hU.mem_nhds hxU), ?_⟩
  have hsubset : e '' (frontier Ω ∩ U) ⊆ graphPoint g '' Icc a b := by
    rintro _ ⟨z, ⟨hzB, hzU⟩, rfl⟩
    refine ⟨e z 0, Ioo_subset_Icc_self (hcoord z hzU), ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · exact graphPoint_first g (e z 0)
    · exact (graphPoint_second g (e z 0)).trans ((hboundary z hzU).mp hzB).symm
  rw [← e.isometry.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1))]
  refine (measure_mono hsubset).trans_lt
    ((hgraph.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)).trans_lt ?_)
  rw [ENNReal.rpow_one, hausdorffMeasure_real]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top isCompact_Icc.measure_lt_top

private theorem boundary_length_pos {Ω : Set Plane} (hnonempty : Ω.Nonempty)
    (hbounded : Bornology.IsBounded Ω) (hsmooth : HasSmoothBoundary Ω) :
    0 < (μH[1] : Measure Plane) (frontier Ω) := by
  have hproper : Ω ≠ univ := by
    intro h
    have hc := hbounded.isCompact_closure
    rw [h, closure_univ] at hc
    exact NoncompactSpace.noncompact_univ hc
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hnonempty, hproper⟩
  obtain ⟨U, e, a, b, g, hU, hxU, hg, hcoord, _, hboundary⟩ := hsmooth x hx
  let u := e x 0
  have hu := hcoord x hxU
  have hgraph_eq : graphPoint g u = e x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact graphPoint_first g u
    · exact (graphPoint_second g u).trans ((hboundary x hxU).mp hx).symm
  have hcont : ContinuousOn (fun t => e.symm (graphPoint g t)) (Ioo a b) := by
    apply e.symm.continuous.comp_continuousOn
    exact ((coordinate_isometry 0).continuous.continuousOn.add
      ((coordinate_isometry 1).continuous.comp_continuousOn hg.continuousOn)).mono
        Ioo_subset_Icc_self
  let V := Ioo a b ∩ (fun t => e.symm (graphPoint g t)) ⁻¹' U
  have hV : IsOpen V := hcont.isOpen_inter_preimage isOpen_Ioo hU
  have huV : u ∈ V := ⟨hu, by simpa [hgraph_eq] using hxU⟩
  let proj : Plane → ℝ := fun z => e z 0
  have hK := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).lipschitz.comp e.isometry.lipschitz
  have hsubset : V ⊆ proj '' frontier Ω := by
    intro t ht
    refine ⟨e.symm (graphPoint g t), (hboundary _ ht.2).mpr ?_, ?_⟩
    · simp [graphPoint_first, graphPoint_second]
    · simp [proj, graphPoint_first]
  have hpositive : 0 < (μH[1] : Measure ℝ) V := by
    rw [hausdorffMeasure_real]
    exact hV.measure_pos volume ⟨u, huV⟩
  have hbound := hK.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (frontier Ω)
  by_contra! h
  rw [nonpos_iff_eq_zero.mp h, mul_zero] at hbound
  exact hpositive.not_ge ((measure_mono hsubset).trans hbound)

private theorem density_split_iff (Ω : Set Plane) (μ : Measure Plane) [IsFiniteMeasure μ]
    [IsFiniteMeasure (interiorArea Ω)] [IsFiniteMeasure (boundaryLength Ω)] :
    HasDensitySplit Ω μ ↔ μ ≪ interiorArea Ω + boundaryLength Ω := by
  have hformula (p q : Plane → ℝ≥0∞) (A : Set Plane) (hA : MeasurableSet A) :
      ((interiorArea Ω).withDensity p + (boundaryLength Ω).withDensity q) A =
        (∫⁻ x in A ∩ Ω, p x ∂volume) +
          ∫⁻ y in A ∩ frontier Ω, q y ∂(Measure.hausdorffMeasure 1) := by
    rw [Measure.add_apply, withDensity_apply _ hA, withDensity_apply _ hA]
    simp only [interiorArea, boundaryLength, Measure.restrict_restrict hA]
  constructor
  · rintro ⟨p, q, _, _, h⟩
    have heq : μ = (interiorArea Ω).withDensity p + (boundaryLength Ω).withDensity q := by
      ext A hA
      rw [h A hA, hformula p q A hA]
    rw [heq]
    exact (withDensity_absolutelyContinuous _ _).add (withDensity_absolutelyContinuous _ _)
  · intro h
    let m := interiorArea Ω + boundaryLength Ω
    let f := μ.rnDeriv m
    rw [← Measure.withDensity_rnDeriv_eq μ m h, withDensity_add_measure]
    exact ⟨f, f, Measure.measurable_rnDeriv _ _, Measure.measurable_rnDeriv _ _, hformula f f⟩

private theorem split_singleton_zero {Ω : Set Plane} {μ : Measure Plane}
    (h : μ ≪ interiorArea Ω + boundaryLength Ω) (x : Plane) : μ {x} = 0 := by
  have : NullSingletonClass (μH[1] : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0 : ℝ) < 1)
  apply h
  rw [Measure.add_apply]
  exact add_eq_zero.mpr
    ⟨Measure.absolutelyContinuous_restrict (measure_singleton x),
      Measure.absolutelyContinuous_restrict (measure_singleton x)⟩

end OMA.S_mo_513832

open OMA.S_mo_513832

theorem OMA.solution : type_of% @OMA.S_mo_513832.main := by
  intro Ω hnonempty _ hΩ hbounded hsmooth
  have harea : volume Ω < ∞ := (measure_mono subset_closure).trans_lt
    hbounded.isCompact_closure.measure_lt_top
  have hlength := boundary_length_lt_top hbounded hsmooth
  have : IsFiniteMeasure (interiorArea Ω) :=
    ⟨by simpa only [interiorArea, Measure.restrict_apply_univ] using harea⟩
  have : IsFiniteMeasure (boundaryLength Ω) :=
    ⟨by simpa only [boundaryLength, Measure.restrict_apply_univ] using hlength⟩
  constructor
  · intro μ hμ _
    exact ⟨density_split_iff Ω μ, fun h y _ =>
      split_singleton_zero ((density_split_iff Ω μ).mp h) y⟩
  · let m := interiorArea Ω + boundaryLength Ω
    have hΩpos : 0 < m Ω := by
      rw [Measure.add_apply, interiorArea, Measure.restrict_apply hΩ.measurableSet, inter_self]
      exact (hΩ.measure_pos volume hnonempty).trans_le le_self_add
    have hBpos : 0 < m (frontier Ω) := by
      rw [Measure.add_apply, boundaryLength,
        Measure.restrict_apply isClosed_frontier.measurableSet, inter_self]
      exact (boundary_length_pos hnonempty hbounded hsmooth).trans_le le_add_self
    have hm0 : m univ ≠ 0 := (hΩpos.trans_le (measure_mono (subset_univ Ω))).ne'
    have hm_top : m univ ≠ ∞ := measure_ne_top m univ
    let μ := (m univ)⁻¹ • m
    have hp : IsProbabilityMeasure μ := ⟨by
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hm_top]⟩
    have hμm : μ ≪ m := by
      intro s hs
      rw [Measure.smul_apply, hs, smul_zero]
    have hclose : m (closure Ω)ᶜ = 0 := by
      rw [Measure.add_apply, interiorArea, boundaryLength,
        Measure.restrict_apply isClosed_closure.measurableSet.compl,
        Measure.restrict_apply isClosed_closure.measurableSet.compl]
      rw [disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff.mpr subset_closure),
        disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff.mpr frontier_subset_closure)]
      simp
    refine ⟨μ, hp, hμm hclose, (density_split_iff Ω μ).mpr hμm, ?_, ?_,
      fun y _ => split_singleton_zero hμm y⟩
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hm_top) hΩpos.ne'
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hm_top) hBpos.ne'

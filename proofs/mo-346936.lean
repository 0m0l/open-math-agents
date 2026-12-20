import OMAStatements.S_mo_346936
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open OMA.S_mo_346936 MeasureTheory Filter Set
open scoped Topology Manifold ContDiff Real

namespace GlueProof

private theorem transfer {P : Type} [TopologicalSpace P] [MeasurableSpace P]
    {n : ℕ} {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (Model (n + 1)) H}
    [ChartedSpace H P] {μ : Measure P} {D E : Set P} {L : Law P} {u w : P → ℝ}
    (hu : Satisfies I μ D L u) (he : IsClosed E) (hc : D ∪ E = univ)
    (hz : μ (D ∩ E) = 0) (hw : EqOn w u D) : Satisfies I μ D L w := by
  have hn : ∀ᵐ p ∂μ, p ∉ D ∩ E := by
    simpa [ae_iff] using hz
  unfold Satisfies at *
  filter_upwards [hu, hn] with p hp hnp
  intro hd
  have h : w =ᶠ[𝓝 p] u := by
    filter_upwards [he.isOpen_compl.mem_nhds (show p ∈ Eᶜ from fun h => hnp ⟨hd,h⟩)] with q hq
    exact hw ((show q ∈ D ∪ E by rw [hc]; trivial).resolve_right hq)
  exact ⟨(hp hd).1.congr_of_eventuallyEq h, (Germ.coe_eq.mpr h).symm ▸ (hp hd).2⟩

private theorem glue (n : ℕ) : TraceComposition n := by
  classical
  intro H _ I P _ _ _ X Y Z _ _ _ _ _ _ μ D E L R s m t hd he hc hz hs hm ht f g
  constructor
  · rintro ⟨w, hw, hl, hr, hb, hf, hg⟩
    exact ⟨⟨w ∘ m, hb⟩, ⟨w, hw.mono subset_union_left, hl, hf, rfl⟩,
      ⟨w, hw.mono subset_union_right, hr, rfl, hg⟩⟩
  rintro ⟨b, ⟨u, hu, hl, hf, hum⟩, ⟨v, hv, hr, hvm, hg⟩⟩
  let w := D.piecewise u v
  have wd : EqOn w u D := fun p hp => piecewise_eq_of_mem _ _ _ hp
  have we : EqOn w v E := by
    intro p hp
    by_cases h : p ∈ D
    · obtain ⟨y, rfl⟩ := hm.symm ▸ (show p ∈ D ∩ E from ⟨h,hp⟩)
      exact (wd h).trans (congrFun (hum.trans hvm.symm) y)
    · exact piecewise_eq_of_notMem _ _ _ h
  have wb : w ∘ m = b.val := by
    rw [← hum]
    exact funext fun y => wd ((hm ▸ mem_range_self y : m y ∈ D ∩ E).1)
  refine ⟨w, (hu.congr wd).union_of_isClosed (hv.congr we) hd he,
    transfer hl he hc hz wd, transfer hr hd (by rwa [union_comm]) (by rwa [inter_comm]) we,
    by rw [wb]; exact b.property, ?_, ?_⟩
  · exact (funext fun x => wd (hs (mem_range_self x))).trans hf
  · exact (funext fun z => we (ht (mem_range_self z))).trans hg

private theorem obstruction (n : ℕ) : ClassicalObstruction n := by
  intro M _ _ hM
  let f : Trace n M := ⟨fun _ => 0, contMDiff_const⟩
  let g : Trace n M := ⟨fun _ => -1, contMDiff_const⟩
  refine ⟨f, f, g, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => 0, fun _ _ => 0, continuousOn_const, continuousOn_const,
      fun _ _ => contMDiff_const, ?_, rfl, rfl⟩
    intro t _ x
    exact ⟨hasDerivAt_const t (0 : ℝ), by simpa using hasDerivAt_const t (0 : ℝ)⟩
  · refine ⟨fun t _ => Real.cos t, fun t _ => -Real.sin t,
      (Real.continuous_cos.comp continuous_fst).continuousOn,
      (Real.continuous_sin.comp continuous_fst).neg.continuousOn,
      fun _ _ => contMDiff_const, ?_, ?_, ?_⟩
    · exact fun t _ _ => ⟨Real.hasDerivAt_cos t, (Real.hasDerivAt_sin t).neg⟩
    · simp [f]
    · simp [g]
  rintro ⟨u, v, hu, hv, _, hd, ha, hb⟩
  obtain ⟨x⟩ := hM
  let F := fun t => u t x * Real.cos t - v t x * Real.sin t
  have hc : ContinuousOn F (Icc 0 π) := by
    have cp : ContinuousOn (fun t : ℝ => (t, x)) (Icc 0 π) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have mp : MapsTo (fun t : ℝ => (t, x)) (Icc 0 π) (Icc 0 π ×ˢ univ) :=
      fun _ ht => ⟨ht, trivial⟩
    exact ((hu.comp cp mp).mul Real.continuous_cos.continuousOn).sub
      ((hv.comp cp mp).mul Real.continuous_sin.continuousOn)
  have hz : ∀ t ∈ Ioo 0 π, HasDerivAt F 0 t := by
    intro t ht
    obtain ⟨du, dv⟩ := hd t ht x
    have d := (du.mul (Real.hasDerivAt_cos t)).sub (dv.mul (Real.hasDerivAt_sin t))
    have e : v t x * Real.cos t + u t x * -Real.sin t -
        (-u t x * Real.sin t + v t x * Real.cos t) = 0 := by ring
    rw [← e]
    exact d
  obtain ⟨c, _, h⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) Real.pi_pos hc hz
  simp [F, ha, hb, f, g, eq_div_iff Real.pi_ne_zero] at h
  exact Real.pi_ne_zero h.symm

end GlueProof

theorem OMA.solution : type_of% @OMA.S_mo_346936.main := by
  exact fun n => ⟨GlueProof.glue n, GlueProof.obstruction n⟩

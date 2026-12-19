import OMAStatements.S_mo_221293

open MeasureTheory Set intervalIntegral Filter
open scoped ENNReal Topology Manifold
noncomputable section
namespace OMA.S_mo_221293

private theorem mass_const_on (T : ℝ) (hT : 0 < T) (M : ℝ → ℝ) (M₀ : ℝ)
    (hM : ContinuousOn M (Ico 0 T))
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → ψ T = 0 →
      -(ψ 0 * M₀) + (∫ t in 0..T, -(deriv ψ t) * M t) = 0) :
    ∀ t ∈ Ico 0 T, M t = M₀ := by
  have hcont : ContinuousOn (fun t => M t - M₀) (Ioo 0 T) :=
    (hM.mono Ioo_subset_Ico_self).sub continuousOn_const
  have hae := (isOpen_Ioo : IsOpen (Ioo 0 T)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume) (hcont.locallyIntegrableOn measurableSet_Ioo)
    (fun g hg hc hs => by
      let ψ (t : ℝ) := ∫ x in t..T, g x
      have hder (t : ℝ) : HasDerivAt ψ (-g t) t :=
        integral_hasDerivAt_left (hg.continuous.intervalIntegrable _ _)
          hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
      have hd : deriv ψ = fun t => -g t := funext fun t => (hder t).deriv
      have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
        contDiff_infty_iff_deriv.mpr ⟨fun t => (hder t).differentiableAt, by rw [hd]; exact hg.neg⟩
      have hw := hweak ψ hψ (by simp [ψ])
      rw [hd] at hw
      simp only [neg_neg] at hw
      have hzero (t : ℝ) (ht : t ∉ Ioc 0 T) : g t = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht' => ht (Ioo_subset_Ioc_self (hs ht')))
      have hgM : Continuous (fun t => g t * M t) := by
        apply continuous_iff_continuousAt.mpr
        intro t
        by_cases ht : t ∈ tsupport g
        · exact hg.continuous.continuousAt.mul
            (hM.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds (hs ht).1 (hs ht).2)
              Ioo_subset_Ico_self))
        · have hz : (fun x => g x * M x) =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds ht] with x hx
            exact mul_eq_zero.mpr (Or.inl (image_eq_zero_of_notMem_tsupport hx))
          exact continuousAt_const.congr_of_eventuallyEq hz
      have hsupport : HasCompactSupport (fun t => g t * M t) :=
        hc.mono fun t ht hg0 => ht (by simp [hg0])
      have hi : Integrable (fun t => g t * M t) volume := hgM.integrable_of_hasCompactSupport hsupport
      have hgi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hc
      have h1 : (∫ t, g t * M t) = ∫ t in 0..T, g t * M t := by
        rw [integral_of_le hT.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
        exact fun t ht => by simp [hzero t ht]
      have h2 : (∫ t, g t) = ψ 0 := by
        change _ = ∫ t in 0..T, g t
        rw [integral_of_le hT.le, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub hi (hgi.mul_const _), MeasureTheory.integral_mul_const, h1, h2]
      linarith)
  have heq : EqOn (fun t => M t - M₀) (fun _ => 0) (Ioo 0 T) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_iff' measurableSet_Ioo |>.mpr hae)
      isOpen_Ioo hcont continuousOn_const
  have heq' := heq.of_subset_closure (hM.sub continuousOn_const) continuousOn_const Ioo_subset_Ico_self
    (by rw [closure_Ioo hT.ne]; exact Ico_subset_Icc_self)
  exact fun t ht => sub_eq_zero.mp (heq' ht)


section OnManifold

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  [MeasurableSpace X] [CompactSpace X]
variable (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) X]
variable (μ : Measure X) [IsFiniteMeasure μ]

omit [TopologicalSpace X] [CompactSpace X] in
theorem continuous_mass : Continuous (SpatialMass μ : Lp ℝ 2 μ → ℝ) := by
  have h (f : Lp ℝ 2 μ) :
      SpatialMass μ f = inner ℝ (Lp.const 2 μ (1 : ℝ)) f := by
    rw [MeasureTheory.L2.inner_def, SpatialMass]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℝ)] with x hx
    rw [hx]
    simp
  exact (show Continuous (fun f : Lp ℝ 2 μ => inner ℝ (Lp.const 2 μ (1 : ℝ)) f) from
    (innerSL ℝ (Lp.const 2 μ (1 : ℝ))).continuous).congr (fun f => (h f).symm)

theorem conservation (T : ℝ) (hT : 0 < T)
    (u : ℝ → Lp ℝ 2 μ) (u₀ : Lp ℝ 2 μ)
    (flux : ℝ → ∀ x : X, TangentSpace I x)
    (hu : ContinuousOn u (Ico 0 T))
    (hweak : ∀ (ψ : ℝ → ℝ) (χ : X → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → ψ T = 0 →
      ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) χ →
      -(ψ 0 * (∫ x, u₀ x * χ x ∂μ)) +
        (∫ t in 0..T, ∫ x, -(deriv ψ t) * (u t x * χ x) +
          ψ t * (mvfderiv I χ x (flux t x)) ∂μ) = 0) :
    ∀ t ∈ Ico 0 T, SpatialMass μ (u t) = SpatialMass μ u₀ := by
  apply mass_const_on T hT (fun t => SpatialMass μ (u t)) (SpatialMass μ u₀)
    ((continuous_mass μ).comp_continuousOn hu)
  intro ψ hψ hψT
  have hw := hweak ψ (fun _ => 1) hψ hψT contMDiff_const
  simpa only [SpatialMass, mvfderiv_const, zero_apply, mul_zero,
    add_zero, mul_one, MeasureTheory.integral_const_mul] using hw

end OnManifold
end OMA.S_mo_221293

open OMA.S_mo_221293

theorem OMA.solution : type_of% @OMA.S_mo_221293.main := @conservation

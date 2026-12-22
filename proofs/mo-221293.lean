import OMAStatements.S_mo_221293

open OMA.S_mo_221293
open MeasureTheory Set intervalIntegral Filter
open scoped ENNReal Topology Manifold InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_221293.main := by
  intro E H X _ _ _ _ _ _ _ I _ _ μ _ T hT u u₀ flux hu hw
  let m : ℝ → ℝ := fun t => SpatialMass μ (u t)
  let c : ℝ := SpatialMass μ u₀
  have hm : ContinuousOn m (Ico 0 T) := by
    have hMass : Continuous (SpatialMass μ) := by
      have he : SpatialMass μ = fun f =>
          (⟪indicatorConstLp 2 (MeasurableSet.univ : MeasurableSet (univ : Set X))
            (measure_ne_top μ univ) (1 : ℝ), f⟫_ℝ) := by
        funext f
        symm
        simpa [SpatialMass] using L2.inner_indicatorConstLp_one
          (MeasurableSet.univ : MeasurableSet (univ : Set X)) (measure_ne_top μ univ) f
      rw [he]
      exact continuous_const.inner continuous_id
    exact hMass.comp_continuousOn hu
  have hm' : ContinuousOn (fun t => m t - c) (Ioo 0 T) :=
    (hm.mono Ioo_subset_Ico_self).sub continuousOn_const
  have htest : ∀ (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → ψ T = 0 →
      -(ψ 0 * c) + (∫ t in 0..T, -(deriv ψ t) * m t) = 0 := by
    intro ψ hψ hψT
    have hh := hw ψ (fun _ => (1 : ℝ)) hψ hψT contMDiff_const
    simpa only [mvfderiv_const, ContinuousLinearMap.zero_apply, mul_one, mul_zero, add_zero, MeasureTheory.integral_const_mul, m, c, SpatialMass] using hh
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo 0 T → m x - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hm'.locallyIntegrableOn measurableSet_Ioo)
    intro g hg hgc hgs
    let ψ : ℝ → ℝ := fun t => -(∫ x in T..t, g x)
    have hd : ∀ t, HasDerivAt ψ (-g t) t := fun t =>
      (hg.continuous.integral_hasStrictDerivAt T t).hasDerivAt.neg
    have hder : deriv ψ = fun t => -g t := funext fun t => (hd t).deriv
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
      apply contDiff_infty_iff_deriv.mpr
      exact ⟨fun t => (hd t).differentiableAt, hder ▸ hg.neg⟩
    have hz : ψ T = 0 := by simp [ψ]
    have hzero := htest ψ hψ hz
    have hp0 : ψ 0 = ∫ x in 0..T, g x := by
      rw [show ψ 0 = -(∫ x in T..0, g x) from rfl, intervalIntegral.integral_symm 0 T, neg_neg]
    rw [hp0, hder] at hzero
    simp only [neg_neg] at hzero
    have hgon : ∀ x ∉ tsupport g, g x = 0 := fun x hx =>
      not_ne_iff.mp (fun h => hx (subset_tsupport g h))
    have hgm : Integrable (fun x => g x * m x) := by
      apply IntegrableOn.integrable_of_forall_notMem_eq_zero
        ((hg.continuous.continuousOn.mul (hm.mono (hgs.trans Ioo_subset_Ico_self))).integrableOn_compact hgc)
      intro x hx
      simp [hgon x hx]
    have hgc' : Integrable (fun x => g x * c) :=
      (hg.continuous.integrable_of_hasCompactSupport hgc).mul_const c
    have heq (f : ℝ → ℝ) : (∫ x in 0..T, g x * f x) = ∫ x, g x * f x := by
      rw [intervalIntegral.integral_of_le hT.le]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hx' : x ∉ tsupport g := fun hh => hx ⟨(hgs hh).1, (hgs hh).2.le⟩
      simp [hgon x hx']
    have hgEq : (∫ x in 0..T, g x) = ∫ x, g x := by
      simpa using heq (fun _ => 1)
    rw [heq, hgEq] at hzero
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hgm hgc', MeasureTheory.integral_mul_const]
    linarith
  have hae' : (fun x => m x - c) =ᵐ[(volume : Measure ℝ).restrict (Ioo 0 T)] (fun _ => 0) :=
    (ae_restrict_iff' measurableSet_Ioo).2 hae
  have hi := Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo hm' continuousOn_const
  have hi' : EqOn m (fun _ => c) (Ioo 0 T) := fun x hx => sub_eq_zero.mp (hi hx)
  have hc := hi'.of_subset_closure hm continuousOn_const Ioo_subset_Ico_self
    (by rw [closure_Ioo hT.ne]; exact Ico_subset_Icc_self)
  intro t ht
  exact hc ht

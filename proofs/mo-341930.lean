import OMAStatements.S_mo_341930
import Mathlib
-- Credit: @pankajarm

open scoped Manifold ContDiff
open Set

namespace OMA.S_mo_341930

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

lemma psi_eq (p0 : M) (z w : E) (hz : z ∈ (chartAt E p0).target) :
    ((chartAt (ModelProd E E) (⟨p0, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).symm (z, w)) =
      (⟨(chartAt E p0).symm z, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p0).symm z w⟩ :
        TangentBundle 𝓘(ℝ, E) M) := by
  have hs : (chartAt E p0).symm z ∈ (chartAt E p0).source := (chartAt E p0).map_target hz
  have h1 := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) (x₀ := p0) hs
  simp only [TangentBundle.chartAt]
  change ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p0).toOpenPartialHomeomorph.symm
    ((chartAt E p0).symm z, w)) = _
  have hb : (chartAt E p0).symm z ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p0).baseSet := by
    simpa using hs
  rw [← Bundle.Trivialization.mk_symm _ hb, ← Bundle.Trivialization.symmL_apply (R := ℝ) _ hb, h1]
  congr 1
  have e1 : (extChartAt 𝓘(ℝ, E) p0) ((chartAt E p0).symm z) = z := by
    simp [hz]
  rw [e1, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  congr 2


lemma A_smooth (α : OneForm (E := E) (M := M))
    (hα : ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) M => α p.1 p.2)) (p0 : M) :
    ContDiffOn ℝ ∞ (fun x : E × E =>
      α ((chartAt E p0).symm x.1) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p0).symm x.1 x.2))
      ((chartAt E p0).target ×ˢ univ) := by
  have h := hα.comp_contMDiffOn
    (contMDiffOn_chart_symm (x := (⟨p0, 0⟩ : TangentBundle 𝓘(ℝ, E) M)) (I := 𝓘(ℝ, E).tangent)
      (n := ∞))
  have ht : (chartAt (ModelProd E E) (⟨p0, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).target =
      (chartAt E p0).target ×ˢ univ := by
    ext ⟨z, w⟩
    exact (TangentBundle.mem_chart_target_iff (I := 𝓘(ℝ, E)) (z, w) _).trans (by rw [mem_prod]; simp)
  rw [ht] at h
  rw [ModelWithCorners.tangent, ← modelWithCornersSelf_prod] at h
  have h2 := contMDiffOn_iff_contDiffOn.mp h
  refine h2.congr ?_
  rintro ⟨z, w⟩ ⟨hz, -⟩
  show _ = (fun p : TangentBundle 𝓘(ℝ, E) M => α p.1 p.2)
    ((chartAt (ModelProd E E) (⟨p0, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).symm (z, w))
  rw [psi_eq p0 z w hz]


omit [IsManifold 𝓘(ℝ, E) ∞ M] in
lemma base_congr (α : OneForm (E := E) (M := M)) {p q : M} (h : p = q) (v : E) :
    α p v = α q v := by subst h; rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
lemma vel_chart (c : ℝ → M) (t : ℝ) (hc : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) c t) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, E) c t 1 = deriv (fun r => chartAt E (c t) (c r)) t := by
  rw [hc.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, ModelWithCorners.range_eq_univ,
    fderivWithin_univ, PartialEquiv.refl_coe, PartialEquiv.refl_symm]
  rfl

lemma pair_eq (α : OneForm (E := E) (M := M)) (p0 : M) (c : ℝ → M) (t : ℝ)
    (hc : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) c t) (hct : c t ∈ (chartAt E p0).source) :
    α (c t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) c t 1) =
      α ((chartAt E p0).symm (chartAt E p0 (c t)))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p0).symm (chartAt E p0 (c t))
          (deriv (fun r => chartAt E p0 (c r)) t)) := by
  have hev : c =ᶠ[nhds t] (chartAt E p0).symm ∘ (fun r => chartAt E p0 (c r)) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((chartAt E p0).open_source.mem_nhds hct)] with r hr
    simp [(chartAt E p0).left_inv hr]
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p0).symm (chartAt E p0 (c t)) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) ((chartAt E p0).map_source hct)
  have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun r => chartAt E p0 (c r)) t :=
    (mdifferentiableAt_atlas (chart_mem_atlas _ _) hct).comp t hc
  have e3 : ((mfderiv 𝓘(ℝ) 𝓘(ℝ, E) c t : ℝ →L[ℝ] E) 1) =
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p0).symm (chartAt E p0 (c t)) : E →L[ℝ] E)
        ((mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun r => chartAt E p0 (c r)) t : ℝ →L[ℝ] E) 1)) :=
    congrArg (fun L : ℝ →L[ℝ] E => L 1) (hev.mfderiv_eq.trans (mfderiv_comp t h1 h2))
  rw [mfderiv_eq_fderiv] at e3
  exact (congrArg (α (c t)) e3).trans (base_congr α ((chartAt E p0).left_inv hct).symm _)


lemma pointwise [FiniteDimensional ℝ E] (α : OneForm (E := E) (M := M))
    (hα : ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) M => α p.1 p.2))
    (Γ : ℝ × ℝ → M) (δ : ℝ) (hδ : 0 < δ)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Γ
      (Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ))) (t : ℝ) :
    deriv (fun s => α (Γ (s, t)) (velocity (fun r => Γ (s, r)) t)) 0 =
      exteriorDerivative α (Γ (0, t)) (velocity (fun s => Γ (s, t)) 0)
        (velocity (fun r => Γ (0, r)) t) +
        deriv (fun r => α (Γ (0, r)) (velocity (fun s => Γ (s, r)) 0)) t := by
  set p0 := Γ (0, t) with hp0
  set φ := chartAt E p0 with hφ
  have hO : IsOpen (Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)) :=
    Metric.isOpen_ball.prod isOpen_univ
  set W := (Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)) ∩ Γ ⁻¹' φ.source with hW
  have hWo : IsOpen W := hΓ.continuousOn.isOpen_inter_preimage hO φ.open_source
  have h0W : ((0 : ℝ), t) ∈ W := ⟨⟨Metric.mem_ball_self hδ, mem_univ _⟩, mem_chart_source E p0⟩
  have hΓat : ∀ q ∈ Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Γ q := fun q hq => hΓ.contMDiffAt (hO.mem_nhds hq)
  set G : ℝ × ℝ → E := fun q => φ (Γ q) with hG
  have hGs : ∀ q ∈ W, ContDiffAt ℝ ∞ G q := by
    intro q hq
    have h1 := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (x := p0) hq.2).comp q
      (hΓat q hq.1)
    exact contMDiffAt_iff_contDiffAt.mp h1
  -- curves
  have hmd1 : ∀ s, (s, t) ∈ Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ) →
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun r => Γ (s, r)) t := by
    intro s hs
    have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r : ℝ => (s, r)) t :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
    exact ((hΓat (s, t) hs).comp t hc).mdifferentiableAt (by simp)
  have hmd2 : ∀ r, ((0 : ℝ), r) ∈ Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ) →
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun s => Γ (s, r)) 0 := by
    intro r hr
    have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => (s, r)) 0 :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)
    exact ((hΓat (0, r) hr).comp 0 hc).mdifferentiableAt (by simp)
  -- the coefficient
  set A : E → E →L[ℝ] ℝ := fun z => (α (φ.symm z)).comp
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => φ.symm w) z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) with hAdef
  have hAapp : ∀ z w, A z w = α (φ.symm z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z w) :=
    fun z w => rfl
  have hA : ContDiffAt ℝ ∞ A (G (0, t)) := by
    have hon : ContDiffOn ℝ ∞ A φ.target := by
      rw [contDiffOn_clm_apply]
      intro w
      have := (A_smooth α hα p0).comp (contDiffOn_id.prodMk contDiffOn_const)
        (s := φ.target) (fun z hz => ⟨hz, mem_univ w⟩)
      exact this
    exact hon.contDiffAt (φ.open_target.mem_nhds (φ.map_source (mem_chart_source E p0)))
  have hAd : DifferentiableAt ℝ A (G (0, t)) := hA.differentiableAt (by simp)
  have hG2 : ∀ q ∈ W, DifferentiableAt ℝ G q := fun q hq => (hGs q hq).differentiableAt (by simp)
  have hGG : DifferentiableAt ℝ (fderiv ℝ G) (0, t) :=
    ((hGs _ h0W).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  -- partial derivatives
  have hpr : ∀ s r, (s, r) ∈ W → deriv (fun r' => G (s, r')) r = fderiv ℝ G (s, r) (0, 1) := by
    intro s r hq
    have h := (hG2 _ hq).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r s).prodMk (hasDerivAt_id r))
    exact h.deriv
  have hps : ∀ s r, (s, r) ∈ W → deriv (fun s' => G (s', r)) s = fderiv ℝ G (s, r) (1, 0) := by
    intro s r hq
    have h := (hG2 _ hq).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s r))
    exact h.deriv
  -- LHS
  have hL : (fun s => α (Γ (s, t)) (velocity (fun r => Γ (s, r)) t)) =ᶠ[nhds 0]
      (fun s => A (G (s, t)) (fderiv ℝ G (s, t) (0, 1))) := by
    have hmem : {s : ℝ | (s, t) ∈ W} ∈ nhds (0 : ℝ) :=
      ((continuous_id.prodMk continuous_const).isOpen_preimage W hWo).mem_nhds h0W
    filter_upwards [hmem] with s hs
    rw [hAapp, ← hpr s t hs]
    exact pair_eq α p0 (fun r => Γ (s, r)) t (hmd1 s hs.1) hs.2
  have hLd : HasDerivAt (fun s => A (G (s, t)) (fderiv ℝ G (s, t) (0, 1)))
      (fderiv ℝ A (G (0, t)) (fderiv ℝ G (0, t) (1, 0)) (fderiv ℝ G (0, t) (0, 1)) +
        A (G (0, t)) (fderiv ℝ (fderiv ℝ G) (0, t) (1, 0) (0, 1))) 0 := by
    have hpath : HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)
    have hg : HasDerivAt (fun s => G (s, t)) (fderiv ℝ G (0, t) (1, 0)) 0 := by
      have h := (hG2 _ h0W).hasFDerivAt.comp_hasDerivAt 0 hpath; exact h
    have hc : HasDerivAt (fun s => A (G (s, t))) (fderiv ℝ A (G (0, t)) (fderiv ℝ G (0, t) (1, 0))) 0 := by
      have h := hAd.hasFDerivAt.comp_hasDerivAt 0 hg; exact h
    have hu0 : HasDerivAt (fun s => fderiv ℝ G (s, t)) (fderiv ℝ (fderiv ℝ G) (0, t) (1, 0)) 0 :=
      hGG.hasFDerivAt.comp_hasDerivAt 0 hpath
    have hu := hu0.clm_apply (hasDerivAt_const 0 ((0 : ℝ), (1 : ℝ)))
    simp only [ContinuousLinearMap.map_zero, add_zero] at hu
    exact hc.clm_apply hu
  -- RHS
  have hR : (fun r => α (Γ (0, r)) (velocity (fun s => Γ (s, r)) 0)) =ᶠ[nhds t]
      (fun r => A (G (0, r)) (fderiv ℝ G (0, r) (1, 0))) := by
    have hmem : {r : ℝ | ((0 : ℝ), r) ∈ W} ∈ nhds t :=
      ((continuous_const.prodMk continuous_id).isOpen_preimage W hWo).mem_nhds h0W
    filter_upwards [hmem] with r hr
    rw [hAapp, ← hps 0 r hr]
    exact pair_eq α p0 (fun s => Γ (s, r)) 0 (hmd2 r hr.1) hr.2
  have hRd : HasDerivAt (fun r => A (G (0, r)) (fderiv ℝ G (0, r) (1, 0)))
      (fderiv ℝ A (G (0, t)) (fderiv ℝ G (0, t) (0, 1)) (fderiv ℝ G (0, t) (1, 0)) +
        A (G (0, t)) (fderiv ℝ (fderiv ℝ G) (0, t) (0, 1) (1, 0))) t := by
    have hpath : HasDerivAt (fun r : ℝ => ((0 : ℝ), r)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t 0).prodMk (hasDerivAt_id t)
    have hg : HasDerivAt (fun r => G (0, r)) (fderiv ℝ G (0, t) (0, 1)) t := by
      have h := (hG2 _ h0W).hasFDerivAt.comp_hasDerivAt t hpath; exact h
    have hc : HasDerivAt (fun r => A (G (0, r))) (fderiv ℝ A (G (0, t)) (fderiv ℝ G (0, t) (0, 1))) t := by
      have h := hAd.hasFDerivAt.comp_hasDerivAt t hg; exact h
    have hu0 : HasDerivAt (fun r => fderiv ℝ G (0, r)) (fderiv ℝ (fderiv ℝ G) (0, t) (0, 1)) t :=
      hGG.hasFDerivAt.comp_hasDerivAt t hpath
    have hu := hu0.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
    simp only [ContinuousLinearMap.map_zero, add_zero] at hu
    exact hc.clm_apply hu
  rw [hL.deriv_eq, hLd.deriv, hR.deriv_eq, hRd.deriv]
  have hu : velocity (fun s => Γ (s, t)) 0 = fderiv ℝ G (0, t) (1, 0) := by
    exact (vel_chart _ _ (hmd2 t h0W.1)).trans (hps 0 t h0W)
  have hv : velocity (fun r => Γ (0, r)) t = fderiv ℝ G (0, t) (0, 1) := by
    exact (vel_chart _ _ (hmd1 0 h0W.1)).trans (hpr 0 t h0W)
  have hcd : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => φ q) p0 w = w := by
    intro w
    have := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E)) (mem_chart_source E p0)
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p0) p0 w = w
    rw [this]
    exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source p0)
  have hsym := (hGs _ h0W).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have key : ∀ a b : E, exteriorDerivative α p0 a b =
      fderiv ℝ A (G (0, t)) a b - fderiv ℝ A (G (0, t)) b a := by
    intro a b
    show fderiv ℝ A (G (0, t)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => φ q) p0 a)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => φ q) p0 b) -
      fderiv ℝ A (G (0, t)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => φ q) p0 b)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : M => φ q) p0 a) = _
    rw [hcd a, hcd b]
  rw [hu, hv, key, hsym]
  ring

end OMA.S_mo_341930

theorem OMA.solution : type_of% @OMA.S_mo_341930.main := by
  intro E M _ _ _ _ _ _ _ _ α hα hω H hH Γ δ hδ hΓ hper γ X
  apply intervalIntegral.integral_congr
  intro t _
  exact OMA.S_mo_341930.pointwise α hα Γ δ hδ hΓ t

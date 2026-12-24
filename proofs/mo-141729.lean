import OMAStatements.S_mo_141729
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/- Crux. For every natural n, every smooth Hausdorff second-countable
n-manifold K and (2*n+1)-manifold Y with the pinned models, every smooth
contact form lambdaY on Y, every smooth Legendrian embedding i : K → Y,
every pair of opens A in ℝ × Jet n K and B in ℝ × Y, and every
W : WeinsteinChart lambdaY i A B, there exist an open S in Jet n K and a
smooth f : S → ℝ with the following properties.
For every x : K, zeroJet x lies in S and f is zero there. For every j : S,
(0, j.val) lies in A. Write (a(j), b(j)) for W.map at that point, with
ambient codomain ℝ × Y. For every j : S and every tangent vector v at j,
df_j(v) = exp(a(j)) * lambdaY(b(j))(db_j(v)) -
  jetForm(j.val)(d(Subtype.val)_j(v)).
The primitive is obtained by integrating the difference along the straight
line from the zero jet to j in its jet fiber. The resulting coordinate
correction is (z, p) ↦ (z + f(z, p), p).
-/

open scoped Manifold ContDiff

private theorem exteriorDerivative_pullback_coordinates
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : F → F →L[ℝ] ℝ} {φ : E → F} {x : E}
    (hα : DifferentiableAt ℝ α (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (v w : E) :
    let β := fun y => (α (φ y)).comp (fderiv ℝ φ y)
    fderiv ℝ β x v w - fderiv ℝ β x w v =
      fderiv ℝ α (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) -
      fderiv ℝ α (φ x) (fderiv ℝ φ x w) (fderiv ℝ φ x v) := by
  dsimp only
  have hφ₁ := hφ.differentiableAt (by decide : (2 : ℕ∞ω) ≠ 0)
  have hφ₂ := (hφ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hs := hφ.isSymmSndFDerivAt (by simp)
  have h := fderiv_clm_comp (hα.comp x hφ₁) hφ₂
  change fderiv ℝ (fun y => (α (φ y)).comp (fderiv ℝ φ y)) x = _ at h
  rw [h, fderiv_comp x hα hφ₁]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  have hs' : fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v := hs v w
  rw [hs']
  ring

open Bundle Set Filter TopologicalSpace OMA.S_mo_141729
open scoped Topology

section

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

private noncomputable def coordinateForm (I : ModelWithCorners ℝ E H)
    (α : OneForm I M) (x : M) (a : E) : E →L[ℝ] ℝ :=
  (α ((extChartAt I x).symm a)).comp (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm a)

private theorem chartSmoothAt {x y : M} (hy : y ∈ (extChartAt I x).source) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x) y := by
  rw [extChartAt_source] at hy
  exact contMDiffOn_extChartAt.contMDiffAt ((chartAt H x).open_source.mem_nhds hy)

private theorem chartSymmSmoothAt {x : M} {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm y :=
  (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hy)

private theorem chartInverseDerivative {x y : M}
    (hy : y ∈ (extChartAt I x).source) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x y)).comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) = ContinuousLinearMap.id ℝ _ := by
  have hmem : (extChartAt I x).source ∈ 𝓝 y := by
    rw [extChartAt_source] at *
    exact (chartAt H x).open_source.mem_nhds hy
  have heq : (⇑(extChartAt I x).symm ∘ ⇑(extChartAt I x)) =ᶠ[𝓝 y] id :=
    Filter.eventually_of_mem hmem fun z hz => (extChartAt I x).left_inv hz
  rw [← mfderiv_comp y
    ((chartSymmSmoothAt ((extChartAt I x).map_source hy)).mdifferentiableAt (by simp))
    ((chartSmoothAt hy).mdifferentiableAt (by simp)), heq.mfderiv_eq, mfderiv_id]


end

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {J : ModelWithCorners ℝ F G}

private def zeroTimeSlice (A : Opens (ℝ × M)) : Opens M :=
  ⟨(fun x => ((0 : ℝ), x)) ⁻¹' A, A.isOpen.preimage (continuous_const.prodMk continuous_id)⟩

private def sliceInclusion (A : Opens (ℝ × M)) (x : zeroTimeSlice A) : A :=
  ⟨(0, x.val), x.property⟩

private theorem sliceInclusion_smooth (A : Opens (ℝ × M)) :
    ContMDiff I (𝓘(ℝ).prod I) ∞ (sliceInclusion A) := by
  apply (ContMDiff.subtypeVal_comp_iff A (sliceInclusion A)).mp
  exact contMDiff_const.prodMk contMDiff_subtype_val

private def cylinderProjection (U : Opens M) (p : cylinder U) : U :=
  ⟨p.val.2, p.property⟩

private theorem cylinderProjection_smooth (U : Opens M) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (cylinderProjection U) := by
  apply (ContMDiff.subtypeVal_comp_iff U (cylinderProjection U)).mp
  exact contMDiff_snd.comp contMDiff_subtype_val

private noncomputable def shiftCylinder {U : Opens M} {V : Opens N}
    (ψ : Diffeomorph I J U V ∞) {g : U → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    Diffeomorph (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) (cylinder U) (cylinder V) ∞ where
  toEquiv :=
    { toFun := fun p =>
        ⟨(p.val.1 + g (cylinderProjection U p), (ψ (cylinderProjection U p)).val),
          (ψ (cylinderProjection U p)).property⟩
      invFun := fun p =>
        let x := ψ.symm (cylinderProjection V p)
        ⟨(p.val.1 - g x, x.val), x.property⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext <;> simp [cylinderProjection]
      right_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext <;> simp [cylinderProjection] }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (cylinder V) _).mp
    have ht : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : cylinder U => p.val.1) :=
      contMDiff_fst.comp contMDiff_subtype_val
    have hx := cylinderProjection_smooth (I := I) U
    exact (ht.add (hg.comp hx)).prodMk (contMDiff_subtype_val.comp (ψ.contMDiff.comp hx))
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (cylinder U) _).mp
    have ht : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ (fun p : cylinder V => p.val.1) :=
      contMDiff_fst.comp contMDiff_subtype_val
    have hx := ψ.symm.contMDiff.comp (cylinderProjection_smooth (I := J) V)
    exact (ht.sub (hg.comp hx)).prodMk (contMDiff_subtype_val.comp hx)

end

open MeasureTheory ContinuousLinearMap
open scoped Interval

private theorem intervalHasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {x : E} {r : ℝ} (hr : 0 < r)
    {G : E → ℝ → ℝ} {G' : E → ℝ → E →L[ℝ] ℝ}
    (hG : ContinuousOn (fun p : E × ℝ => G p.1 p.2)
      (Metric.closedBall x r ×ˢ Icc (0 : ℝ) 1))
    (hG' : ContinuousOn (fun p : E × ℝ => G' p.1 p.2)
      (Metric.closedBall x r ×ˢ Icc (0 : ℝ) 1))
    (hGD : ∀ {y t}, y ∈ Metric.closedBall x r → t ∈ Icc (0 : ℝ) 1 →
      HasFDerivAt (fun z => G z t) (G' y t) y) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, G y t) (∫ t in (0 : ℝ)..1, G' x t) x := by
  have hxc : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have hGc {y} (hy : y ∈ Metric.closedBall x r) :
      ContinuousOn (G y) (Icc (0 : ℝ) 1) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hy, ht⟩)
  have hG'c : ContinuousOn (G' x) (Icc (0 : ℝ) 1) :=
    hG'.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hxc, ht⟩)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x r).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image hG'.norm
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hIoc : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have hmeas (y) (hy : y ∈ Metric.closedBall x r) :
      AEStronglyMeasurable (G y) μ := ((hGc hy).mono hIoc).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂μ, ∀ y ∈ Metric.closedBall x r, ‖G' y t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht y hy
    exact hM ⟨(y, t), ⟨hy, hIoc ht⟩, rfl⟩
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ Metric.closedBall x r,
      HasFDerivAt (fun z => G z t) (G' y t) y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht y hy
    exact hGD hy (hIoc ht)
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hGint : Integrable (G x) μ := by
    have h : ContinuousOn (G x) (uIcc (0 : ℝ) 1) := uIcc_of_le h01 ▸ hGc hxc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).1 h.intervalIntegrable
  have hG'meas : AEStronglyMeasurable (G' x) μ :=
    (hG'c.mono hIoc).aestronglyMeasurable measurableSet_Ioc
  simpa only [intervalIntegral.integral_of_le h01] using
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
      (Metric.closedBall_mem_nhds x hr)
      (Filter.eventually_of_mem (Metric.closedBall_mem_nhds x hr) hmeas)
      hGint hG'meas hbound (integrable_const M) hdiff

private theorem exteriorDerivative_exp_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E → E →L[ℝ] ℝ} (p : ℝ × E) (hα : DifferentiableAt ℝ α p.2)
    (v w : ℝ × E) :
    let β := fun q : ℝ × E => Real.exp q.1 • (α q.2).comp (ContinuousLinearMap.snd ℝ ℝ E)
    fderiv ℝ β p v w - fderiv ℝ β p w v =
      Real.exp p.1 * (v.1 * α p.2 w.2 - w.1 * α p.2 v.2 +
        (fderiv ℝ α p.2 v.2 w.2 - fderiv ℝ α p.2 w.2 v.2)) := by
  dsimp only
  have h₁ : HasFDerivAt (fun q : ℝ × E => Real.exp q.1)
      ((Real.exp p.1) • ContinuousLinearMap.fst ℝ ℝ E) p := by
    exact (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
  have h₂ := (hα.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt)
  change HasFDerivAt (fun q : ℝ × E => α q.2) _ p at h₂
  have h₃ := h₂.clm_comp (hasFDerivAt_const
    (c := ContinuousLinearMap.snd ℝ ℝ E) (x := p))
  have h := (h₁.smul h₃).fderiv
  change fderiv ℝ (fun q : ℝ × E =>
    Real.exp q.1 • (α q.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) p = _ at h
  rw [h]
  have hfst (y : ℝ × E) : ContinuousLinearMap.fst ℝ ℝ E y = y.1 := rfl
  have hsnd (y : ℝ × E) : ContinuousLinearMap.snd ℝ ℝ E y = y.2 := rfl
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.smulRight_apply, map_zero, hfst, hsnd,
    smul_eq_mul, add_zero, zero_add]
  ring

set_option maxHeartbeats 650000 in
private theorem radialPrimitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {β : E → E →L[ℝ] ℝ} {S : Set E} (hS : IsOpen S)
    (hβ : ContDiffOn ℝ ∞ β S)
    (hclosed : ∀ x ∈ S, ∀ v w : E, fderiv ℝ β x v w = fderiv ℝ β x w v)
    (B : E →L[ℝ] E) (x : E)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x + (t - 1) • B x ∈ S) :
    HasFDerivAt
      (fun y => ∫ t in (0 : ℝ)..1, β (y + (t - 1) • B y) (B y))
      (β x - (β (x - B x)).comp (ContinuousLinearMap.id ℝ E - B)) x := by
  let R : ℝ → E →L[ℝ] E := fun t => ContinuousLinearMap.id ℝ E + (t - 1) • B
  let P : E × ℝ → E := fun p => R p.2 p.1
  have hR : Continuous R :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hP : Continuous P := (hR.comp continuous_snd).clm_apply continuous_fst
  have hseg : ({x} : Set E) ×ˢ Icc (0 : ℝ) 1 ⊆ P ⁻¹' S := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact hx t ht
  obtain ⟨A, J, hA, hJ, hxA, hIJ, hAJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hS.preimage hP) hseg
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (hxA (mem_singleton x)))
  let T := Metric.closedBall x (r / 2) ×ˢ Icc (0 : ℝ) 1
  have hr' : 0 < r / 2 := by positivity
  have hT : MapsTo P T S := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact hAJ ⟨hball (Metric.closedBall_subset_ball (by linarith) hy), hIJ ht⟩
  let G : E → ℝ → ℝ := fun y t => β (R t y) (B y)
  let G' : E → ℝ → E →L[ℝ] ℝ := fun y t =>
    (β (R t y)).comp B + ((fderiv ℝ β (R t y)).comp (R t)).flip (B y)
  have hG : ContinuousOn (fun p : E × ℝ => G p.1 p.2) T :=
    (hβ.continuousOn.comp hP.continuousOn hT).clm_apply
      (B.continuous.comp continuous_fst).continuousOn
  have hG' : ContinuousOn (fun p : E × ℝ => G' p.1 p.2) T := by
    have hβ' := (hβ.fderiv_of_isOpen hS (m := 0) (by simp)).continuousOn
    have h₁ : ContinuousOn (fun p : E × ℝ => (β (R p.2 p.1)).comp B) T :=
      (hβ.continuousOn.comp hP.continuousOn hT).clm_comp continuousOn_const
    have h₂ : ContinuousOn (fun p : E × ℝ => (fderiv ℝ β (R p.2 p.1)).comp (R p.2)) T :=
      (hβ'.comp hP.continuousOn hT).clm_comp (hR.comp continuous_snd).continuousOn
    have h₃ : ContinuousOn (fun p : E × ℝ =>
      ((fderiv ℝ β (R p.2 p.1)).comp (R p.2)).flip) T :=
      (flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn h₂
    exact h₁.add (h₃.clm_apply (B.continuous.comp continuous_fst).continuousOn)
  have hGD {y t} (hy : y ∈ Metric.closedBall x (r / 2)) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasFDerivAt (fun z => G z t) (G' y t) y := by
    have hyS : R t y ∈ S := hT (x := (y, t)) ⟨hy, ht⟩
    have hβy : DifferentiableAt ℝ β (R t y) :=
      (hβ.contDiffAt (hS.mem_nhds hyS)).differentiableAt (by simp)
    have h := hβy.hasFDerivAt.comp y (R t).hasFDerivAt
    change HasFDerivAt (fun z => β (R t z))
      ((fderiv ℝ β (R t y)).comp (R t)) y at h
    exact h.clm_apply B.hasFDerivAt
  have hxc : x ∈ Metric.closedBall x (r / 2) := Metric.mem_closedBall_self hr'.le
  have hG'c : ContinuousOn (G' x) (Icc (0 : ℝ) 1) := by
    let pair : ℝ → E × ℝ := fun t => (x, t)
    have hp : Continuous pair := continuous_const.prodMk continuous_id
    have hmem : MapsTo pair (Icc (0 : ℝ) 1) T := fun _ ht => ⟨hxc, ht⟩
    change ContinuousOn ((fun p : E × ℝ => G' p.1 p.2) ∘ pair) _
    exact hG'.comp hp.continuousOn hmem
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le h01
  have hG'int : IntervalIntegrable (G' x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact hG'c
  have hder : HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, G y t)
      (∫ t in (0 : ℝ)..1, G' x t) x :=
    intervalHasFDerivAt (x := x) (r := r / 2) (G := G) (G' := G') hr' hG hG'
      (fun hy ht => hGD hy ht)
  have heval (v : E) :
      (∫ t in (0 : ℝ)..1, G' x t) v = (β x - (β (x - B x)).comp
        (ContinuousLinearMap.id ℝ E - B)) v := by
    let H : ℝ → ℝ := fun t => β (R t x) (R t v)
    have hH (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt H (G' x t v) t := by
      have hRx (w : E) : HasDerivAt (fun s => R s w) (B w) t := by
        have h := (hasDerivAt_const t w).add (((hasDerivAt_id t).sub
          (hasDerivAt_const t (1 : ℝ))).smul_const (B w))
        convert h using 1
        · ext s
          rfl
        · simp
      have htS : R t x ∈ S := hx t ht
      have hβx : DifferentiableAt ℝ β (R t x) :=
        (hβ.contDiffAt (hS.mem_nhds htS)).differentiableAt (by simp)
      have hh : HasDerivAt H
          (fderiv ℝ β (R t x) (B x) (R t v) + β (R t x) (B v)) t :=
        (hβx.hasFDerivAt.comp_hasDerivAt t (hRx x)).clm_apply (hRx v)
      have hvalue : G' x t v = fderiv ℝ β (R t x) (B x) (R t v) + β (R t x) (B v) := by
        simp only [G', ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply]
        rw [hclosed (R t x) htS (R t v) (B x)]
        exact add_comm _ _
      rw [hvalue]
      exact hh
    have hFTC : (∫ t in (0 : ℝ)..1, G' x t v) = H 1 - H 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · simpa only [huIcc] using hH
      · apply ContinuousOn.intervalIntegrable
        rw [huIcc]
        exact hG'c.clm_apply continuousOn_const
    rw [intervalIntegral.integral_of_le h01,
      ContinuousLinearMap.integral_apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01).1 hG'int),
      ← intervalIntegral.integral_of_le h01, hFTC]
    simp [H, R, sub_smul, sub_eq_add_neg]
  have hEq : (∫ t in (0 : ℝ)..1, G' x t) =
      β x - (β (x - B x)).comp (ContinuousLinearMap.id ℝ E - B) :=
    ContinuousLinearMap.ext heval
  rw [hEq] at hder
  exact hder

open Bundle OMA.S_mo_141729

private theorem smoothCoordinateForm
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [IsManifold I ∞ M] {α : OneForm I M}
    (hα : ContMDiff I.tangent 𝓘(ℝ) ∞ (fun v : TangentBundle I M => α v.1 v.2))
    (x : M) :
    ContDiffOn ℝ ∞ (coordinateForm I α x) (extChartAt I x).target := by
  let c := extChartAt I x
  let e := 𝓘(ℝ, E)
  have ho : IsOpen c.target := isOpen_extChartAt_target x
  have hu : UniqueMDiffOn e c.target := ho.uniqueMDiffOn
  have hs : ContMDiffOn e I ∞ c.symm c.target := contMDiffOn_extChartAt_symm x
  have ht := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  rw [contDiffOn_clm_apply]
  intro v
  let s : E → TangentBundle e E := fun a => ⟨a, v⟩
  have hsec : ContMDiff e e.tangent ∞ s := by
    change ContMDiff e e.tangent ∞ ((tangentBundleModelSpaceHomeomorph e).symm ∘
      fun a : E => (a, v))
    apply contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp
    have hprod : ContMDiff e (e.prod e) ∞ (fun a : E => (a, v)) :=
      contMDiff_id.prodMk contMDiff_const
    rw [chartedSpaceSelf_prod] at hprod
    exact hprod
  have maps : MapsTo s c.target (TotalSpace.proj ⁻¹' c.target) := fun _ ha => ha
  have h := hα.comp_contMDiffOn (ht.comp hsec.contMDiffOn maps)
  apply (contMDiffOn_iff_contDiffOn).mp
  refine h.congr (fun a ha => ?_)
  change α (c.symm a) (mfderiv e I c.symm a v) =
    α (c.symm a) (mfderivWithin e I c.symm c.target a v)
  rw [mfderivWithin_eq_mfderiv (hu a ha) ((chartSymmSmoothAt ha).mdifferentiableAt (by simp))]


private theorem radialPrimitive_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {β : E → E →L[ℝ] ℝ} {S T : Set E} (hS : IsOpen S) (hT : IsOpen T)
    (hβ : ContDiffOn ℝ ∞ β S)
    (hclosed : ∀ x ∈ S, ∀ v w : E, fderiv ℝ β x v w = fderiv ℝ β x w v)
    (B : E →L[ℝ] E) (hzero : ∀ x ∈ T, β (x - B x) = 0)
    (hseg : ∀ x ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, x + (t - 1) • B x ∈ S) :
    let f := fun x => ∫ t in (0 : ℝ)..1, β (x + (t - 1) • B x) (B x)
    ContDiffOn ℝ ∞ f T ∧
      (∀ x ∈ T, HasFDerivAt f (β x) x) ∧
      (∀ x, B x = 0 → f x = 0) := by
  intro f
  have hTS : T ⊆ S := by
    intro x hx
    have h : x + (1 - 1 : ℝ) • B x ∈ S := hseg x hx 1 (by norm_num)
    simpa using h
  have hd (x) (hx : x ∈ T) : HasFDerivAt f (β x) x := by
    simpa [hzero x hx] using radialPrimitive hS hβ hclosed B x (hseg x hx)
  refine ⟨?_, hd, ?_⟩
  · rw [contDiffOn_infty_iff_fderiv_of_isOpen hT]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      (hβ.mono hTS).congr (fun x hx => (hd x hx).fderiv)⟩
  · intro x hx
    simp [f, hx]

private theorem verticalStrip_open {P : Type*} [TopologicalSpace P] {S : Set (ℝ × P)}
    (hS : IsOpen S) :
    IsOpen {p : ℝ × P | ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ S} := by
  let f : (ℝ × P) × ℝ → ℝ × P := fun r => (r.2 * r.1.1, r.1.2)
  have hf : Continuous f :=
    (continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hp' : ({p} : Set (ℝ × P)) ×ˢ Icc (0 : ℝ) 1 ⊆ f ⁻¹' S := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    obtain rfl := mem_singleton_iff.mp hq
    exact hp t ht
  obtain ⟨A, J, hA, _, hpA, hIJ, hAJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hS.preimage hf) hp'
  apply Filter.mem_of_superset (hA.mem_nhds (hpA (mem_singleton p)))
  exact fun q hq s hs => hAJ (a := (q, s)) ⟨hq, hIJ hs⟩

private theorem verticalStrip_interval {P : Type*} {S : Set (ℝ × P)} {p : P}
    {a : ℝ} (ha : ∀ s ∈ Icc (0 : ℝ) 1, (s * a, p) ∈ S) :
    ∀ t ∈ uIcc 0 a, (t, p) ∈ S := by
  intro t ht
  rcases lt_trichotomy a 0 with hn | he | hp
  · have ht' : t ∈ Icc a 0 := by rwa [uIcc_comm, uIcc_of_le hn.le] at ht
    have hh : t / a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg_iff.mpr (Or.inr ⟨ht'.2, hn.le⟩), (div_le_iff_of_neg hn).2 (by simpa using ht'.1)⟩
    simpa [div_mul_cancel₀ _ hn.ne] using ha (t / a) hh
  · subst a
    have : t = 0 := by simpa using ht
    subst t
    simpa using ha 0 (by norm_num)
  · rw [uIcc_of_le hp.le] at ht
    have hh : t / a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hp.le, (div_le_iff₀ hp).2 (by simpa using ht.2)⟩
    simpa [div_mul_cancel₀ _ hp.ne'] using ha (t / a) hh

private theorem verticalStrip_injOn {P : Type*} {S : Set (ℝ × P)}
    {f : ℝ × P → ℝ} {q : ℝ × P → ℝ}
    (hf : ∀ p ∈ S, HasDerivAt (fun t => f (t, p.2)) (q p) p.1)
    (hq : ∀ p ∈ S, 0 < q p) :
    InjOn (fun p : ℝ × P => (f p, p.2))
      {p : ℝ × P | ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ S} := by
  rintro ⟨a, p⟩ ha ⟨b, q'⟩ hb hab
  obtain rfl : p = q' := congrArg Prod.snd hab
  have hfval : f (a, p) = f (b, p) := congrArg Prod.fst hab
  have hS (c d : ℝ) (hc : ∀ s ∈ Icc (0 : ℝ) 1, (s * c, p) ∈ S)
      (hd : ∀ s ∈ Icc (0 : ℝ) 1, (s * d, p) ∈ S) :
      ∀ t ∈ Icc c d, (t, p) ∈ S := by
    intro t ht
    rcases le_or_gt t 0 with ht₀ | ht₀
    · exact verticalStrip_interval hc t ⟨(min_le_right 0 c).trans ht.1, ht₀.trans (le_max_left 0 c)⟩
    · exact verticalStrip_interval hd t ⟨(min_le_left 0 d).trans ht₀.le, ht.2.trans (le_max_right 0 d)⟩
  have hmono (c d : ℝ) (hc : ∀ s ∈ Icc (0 : ℝ) 1, (s * c, p) ∈ S)
      (hd : ∀ s ∈ Icc (0 : ℝ) 1, (s * d, p) ∈ S) (hcd : c < d) :
      f (c, p) < f (d, p) := by
    apply (strictMonoOn_of_deriv_pos (convex_Icc c d) _ _)
      ⟨le_rfl, hcd.le⟩ ⟨hcd.le, le_rfl⟩ hcd
    · exact fun t ht => (hf (t, p) (hS c d hc hd t ht)).continuousAt.continuousWithinAt
    · intro t ht
      have h := hS c d hc hd t (interior_subset ht)
      rw [(hf (t, p) h).deriv]
      exact hq (t, p) h
  rcases lt_trichotomy a b with h | h | h
  · exact ((hmono a b ha hb h).ne hfval).elim
  · subst b
    rfl
  · exact ((hmono b a hb ha h).ne hfval.symm).elim

private theorem verticalBlock_injective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : (ℝ × E) →L[ℝ] (ℝ × F)) (hD : Function.Injective D)
    (hvertical : D (1, 0) = (1, 0)) :
    Function.Injective (fun v : E => (D (0, v)).2) := by
  intro v w h
  let a := (D (0, v)).1 - (D (0, w)).1
  have heq : D (0, v) = D (a, w) := by
    have hm : (a, w) = (0, w) + a • ((1 : ℝ), (0 : E)) := by simp
    rw [hm, D.map_add, D.map_smul, hvertical]
    apply Prod.ext
    · change (D (0, v)).1 = (D (0, w)).1 + a * 1
      simp [a]
    · change (D (0, v)).2 = (D (0, w)).2 + a • (0 : F)
      simpa using h
  exact congrArg Prod.snd (hD heq)



private noncomputable def symplectizationPrimitive
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (α : OneForm I M) :
    OneForm (𝓘(ℝ).prod I) (ℝ × M) :=
  fun p => Real.exp p.1 • (α p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)

private theorem exteriorDerivative_symplectization
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {α : OneForm I M} (p : ℝ × M)
    (hα : DifferentiableAt ℝ (coordinateForm I α p.2) (extChartAt I p.2 p.2))
    (v w : ℝ × E) :
    exteriorDerivative (𝓘(ℝ).prod I) (symplectizationPrimitive I α) p v w =
      symplectizationForm I α p v w := by
  let J := 𝓘(ℝ).prod I
  let c := extChartAt I p.2
  let b := extChartAt J p
  have hb : (⇑b : ℝ × M → ℝ × E) = Prod.map id c := by
    dsimp only [b, J, c]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hbs : (⇑b.symm : ℝ × E → ℝ × M) = Prod.map id c.symm := by
    dsimp only [b, J, c]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hbt : b.target = Set.univ ×ˢ c.target := by
    dsimp only [b, J, c]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hder : mfderiv J 𝓘(ℝ, ℝ × E) b p =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv I 𝓘(ℝ, E) c p.2) := by
    rw [hb]
    have h := mfderiv_prodMap
      (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := p.1))
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H p.2))
    rw [mfderiv_id] at h
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  have hders (q : ℝ × E) (hq : q ∈ b.target) :
      mfderiv 𝓘(ℝ, ℝ × E) J b.symm q =
        (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv 𝓘(ℝ, E) I c.symm q.2) := by
    have hc : q.2 ∈ c.target := (hbt ▸ hq).2
    rw [hbs]
    have h := mfderiv_prodMap
      (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := q.1))
      ((chartSymmSmoothAt hc).mdifferentiableAt (by simp))
    rw [mfderiv_id] at h
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  have heq : coordinateForm J (symplectizationPrimitive I α) p =ᶠ[𝓝 (b p)]
      (fun q : ℝ × E => Real.exp q.1 •
        (coordinateForm I α p.2 q.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) := by
    have ht : b.target ∈ 𝓝 (b p) :=
      (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
    filter_upwards [ht] with q hq
    apply ContinuousLinearMap.ext
    intro v
    change symplectizationPrimitive I α (b.symm q)
      (mfderiv 𝓘(ℝ, ℝ × E) J b.symm q v) = _
    rw [hders q hq, hbs]
    rfl
  change fderiv ℝ (coordinateForm J (symplectizationPrimitive I α) p) (b p)
      (mfderiv J 𝓘(ℝ, ℝ × E) b p v) (mfderiv J 𝓘(ℝ, ℝ × E) b p w) -
    fderiv ℝ (coordinateForm J (symplectizationPrimitive I α) p) (b p)
      (mfderiv J 𝓘(ℝ, ℝ × E) b p w) (mfderiv J 𝓘(ℝ, ℝ × E) b p v) = _
  rw [heq.fderiv_eq, hder, hb]
  have hback (u : E) :
      coordinateForm I α p.2 (c p.2) (mfderiv I 𝓘(ℝ, E) c p.2 u) = α p.2 u := by
    have he := DFunLike.congr_fun
      (chartInverseDerivative (I := I) (mem_extChartAt_source (I := I) p.2)) u
    change mfderiv 𝓘(ℝ, E) I c.symm (c p.2) (mfderiv I 𝓘(ℝ, E) c p.2 u) = u at he
    have hc : c.symm (c p.2) = p.2 := c.left_inv (mem_extChartAt_source (I := I) p.2)
    change α (c.symm (c p.2))
      (mfderiv 𝓘(ℝ, E) I c.symm (c p.2) (mfderiv I 𝓘(ℝ, E) c p.2 u)) = α p.2 u
    rw [he]
    exact congrArg (fun y : M => α y u) hc
  have h := exteriorDerivative_exp_coordinates (p.1, c p.2) hα
    (v.1, mfderiv I 𝓘(ℝ, E) c p.2 v.2) (w.1, mfderiv I 𝓘(ℝ, E) c p.2 w.2)
  dsimp only at h
  rw [hback v.2, hback w.2] at h
  exact h


section

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

private noncomputable def pullForm (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (f : M → N) (α : OneForm J N) : OneForm I M :=
  fun x => (α (f x)).comp (mfderiv I J f x)

private theorem pullForm_coordinates {α : OneForm J N} {f : M → N} {S : Set M}
    (hS : IsOpen S) (hf : ContMDiffOn I J ∞ f S) (x : M) (q : E)
    (hq : q ∈ (extChartAt I x).target) (hS' : (extChartAt I x).symm q ∈ S) :
    let c := extChartAt I x
    let y := f (c.symm q)
    let b := extChartAt J y
    let φ : E → F := b ∘ f ∘ c.symm
    ContDiffAt ℝ ∞ φ q ∧
      coordinateForm I (pullForm I J f α) x =ᶠ[𝓝 q]
        (fun a => (coordinateForm J α y (φ a)).comp (fderiv ℝ φ a)) := by
  intro c y b φ
  have hc : ContMDiffAt 𝓘(ℝ, E) I ∞ c.symm q := chartSymmSmoothAt hq
  have hfc := hf.contMDiffAt (hS.mem_nhds hS')
  have hb : ContMDiffAt J 𝓘(ℝ, F) ∞ b y := contMDiffAt_extChartAt
  have hcomp := hfc.comp q hc
  refine ⟨(hb.comp q hcomp).contDiffAt, ?_⟩
  have hct : c.target ∈ 𝓝 q := (isOpen_extChartAt_target x).mem_nhds hq
  have hSt : ∀ᶠ a in 𝓝 q, c.symm a ∈ S := hc.continuousAt.preimage_mem_nhds (hS.mem_nhds hS')
  have hbS : b.source ∈ 𝓝 y := by
    rw [show b.source = (chartAt G y).source from extChartAt_source J y]
    exact (chartAt G y).open_source.mem_nhds (mem_chart_source G y)
  have hbt : ∀ᶠ a in 𝓝 q, f (c.symm a) ∈ b.source :=
    hcomp.continuousAt.preimage_mem_nhds hbS
  filter_upwards [hct, hSt, hbt] with a ha haS hab
  have h₁ := (chartSymmSmoothAt ha).mdifferentiableAt (by simp)
  have h₂ := (hf.contMDiffAt (hS.mem_nhds haS)).mdifferentiableAt (by simp)
  have h₃ := (chartSmoothAt hab).mdifferentiableAt (by simp)
  have hd : fderiv ℝ φ a = (mfderiv J 𝓘(ℝ, F) b (f (c.symm a))).comp
      ((mfderiv I J f (c.symm a)).comp (mfderiv 𝓘(ℝ, E) I c.symm a)) := by
    rw [← mfderiv_eq_fderiv, show φ = ⇑b ∘ (f ∘ ⇑c.symm) from rfl,
      mfderiv_comp a h₃ (h₂.comp a h₁), mfderiv_comp a h₂ h₁]
    rfl
  have hinv : b.symm (φ a) = f (c.symm a) := b.left_inv hab
  simp only [coordinateForm, pullForm, hd]
  change _ = (α (b.symm (φ a))).comp ((mfderiv 𝓘(ℝ, F) J b.symm (φ a)).comp (_ ∘L _))
  rw [hinv]
  apply ContinuousLinearMap.ext
  intro v
  let d := mfderiv I J f (c.symm a) (mfderiv 𝓘(ℝ, E) I c.symm a v)
  exact congrArg (α (f (c.symm a)))
    (DFunLike.congr_fun (chartInverseDerivative hab) d).symm

private theorem pullForm_coordinates_smooth {α : OneForm J N} {f : M → N} {S : Set M}
    (hS : IsOpen S) (hf : ContMDiffOn I J ∞ f S)
    (hα : ∀ y, ContDiffAt ℝ ∞ (coordinateForm J α y) (extChartAt J y y))
    (x : M) :
    ContDiffOn ℝ ∞ (coordinateForm I (pullForm I J f α) x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' S) := by
  intro q hq
  obtain ⟨hφ, heq⟩ := pullForm_coordinates (α := α) hS hf x q hq.1 hq.2
  have h := (hα (f ((extChartAt I x).symm q))).comp q hφ
  exact ((h.clm_comp (hφ.fderiv_right (by simp))).congr_of_eventuallyEq heq).contDiffWithinAt

private theorem exteriorDerivative_pullback_on
    {α : OneForm J N} {f : M → N} {S : Set M} (hS : IsOpen S) (hf : ContMDiffOn I J ∞ f S)
    (x : M) (hx : x ∈ S)
    (hα : DifferentiableAt ℝ (coordinateForm J α (f x)) (extChartAt J (f x) (f x)))
    (v w : TangentSpace I x) :
    exteriorDerivative I (pullForm I J f α) x v w =
      exteriorDerivative J α (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  let a := extChartAt I x
  let b := extChartAt J (f x)
  let φ : E → F := b ∘ f ∘ a.symm
  let da := mfderiv I 𝓘(ℝ, E) a x
  let db := mfderiv J 𝓘(ℝ, F) b (f x)
  have hax : a.symm (a x) = x := a.left_inv (mem_extChartAt_source x)
  have hp : φ (a x) = b (f x) := by simp only [φ, Function.comp_apply, hax]
  have hS' : a.symm (a x) ∈ S := by rwa [hax]
  obtain ⟨hφ, heq⟩ := pullForm_coordinates (α := α) hS hf x (a x) (mem_extChartAt_target x) hS'
  change ContDiffAt ℝ ∞ ((extChartAt J (f (a.symm (a x)))) ∘ f ∘ a.symm) (a x) at hφ
  change coordinateForm I (pullForm I J f α) x =ᶠ[𝓝 (a x)]
    (fun y => (coordinateForm J α (f (a.symm (a x)))
      ((extChartAt J (f (a.symm (a x)))) (f (a.symm y)))).comp
      (fderiv ℝ ((extChartAt J (f (a.symm (a x)))) ∘ f ∘ a.symm) y)) at heq
  rw [hax] at hφ heq
  change ContDiffAt ℝ ∞ φ (a x) at hφ
  change coordinateForm I (pullForm I J f α) x =ᶠ[𝓝 (a x)]
    (fun y => (coordinateForm J α (f x) (φ y)).comp (fderiv ℝ φ y)) at heq
  have hvec (u : TangentSpace I x) : fderiv ℝ φ (a x) (da u) = db (mfderiv I J f x u) := by
    have h₁ := (chartSymmSmoothAt (mem_extChartAt_target (I := I) x)).mdifferentiableAt (by simp)
    have h₂ := (hf.contMDiffAt (hS.mem_nhds hS')).mdifferentiableAt (by simp)
    have h₃ : MDifferentiableAt J 𝓘(ℝ, F) b (f (a.symm (a x))) := by
      rw [hax]
      exact mdifferentiableAt_extChartAt (mem_chart_source G (f x))
    have hd : fderiv ℝ φ (a x) = (mfderiv J 𝓘(ℝ, F) b (f (a.symm (a x)))).comp
        ((mfderiv I J f (a.symm (a x))).comp (mfderiv 𝓘(ℝ, E) I a.symm (a x))) := by
      rw [← mfderiv_eq_fderiv, show φ = ⇑b ∘ (f ∘ ⇑a.symm) from rfl,
        mfderiv_comp (a x) h₃ (h₂.comp (a x) h₁), mfderiv_comp (a x) h₂ h₁]
      rfl
    have hInv : mfderiv 𝓘(ℝ, E) I a.symm (a x) (da u) = u :=
      DFunLike.congr_fun (chartInverseDerivative (mem_extChartAt_source (I := I) x)) u
    rw [hd, hax]
    change db (mfderiv I J f x (mfderiv 𝓘(ℝ, E) I a.symm (a x) (da u))) = _
    rw [hInv]
  have hα' : DifferentiableAt ℝ (coordinateForm J α (f x)) (φ (a x)) := hp ▸ hα
  have h := exteriorDerivative_pullback_coordinates hα' (hφ.of_le (by decide)) (da v) (da w)
  change
    fderiv ℝ (coordinateForm I (pullForm I J f α) x) (a x) (da v) (da w) -
    fderiv ℝ (coordinateForm I (pullForm I J f α) x) (a x) (da w) (da v) =
    fderiv ℝ (coordinateForm J α (f x)) (b (f x))
      (db (mfderiv I J f x v)) (db (mfderiv I J f x w)) -
    fderiv ℝ (coordinateForm J α (f x)) (b (f x))
      (db (mfderiv I J f x w)) (db (mfderiv I J f x v))
  rw [heq.fderiv_eq]
  simpa only [hp, hvec] using h

end


section

variable {n : ℕ} {K : Type*} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  [IsManifold (model n) ∞ K]

private abbrev JetE (n : ℕ) := ℝ × (Eucl n × (Eucl n →L[ℝ] ℝ))

private noncomputable def jetCoordinateCovector (n : ℕ) (a : JetE n) : JetE n →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _ -
    a.2.2.comp ((ContinuousLinearMap.fst ℝ (Eucl n) _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))

private theorem cotangentTriv_baseSet (x : K) :
    (trivializationAt (Eucl n →L[ℝ] ℝ)
      (fun y : K => TangentSpace (model n) y →L[ℝ] Bundle.Trivial K ℝ y) x).baseSet =
      (chartAt (Eucl n) x).source := by
  rw [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
  exact Set.inter_univ _

private theorem tangentTriv_symmL (x y : K) (hy : y ∈ (chartAt (Eucl n) x).source) :
    (trivializationAt (Eucl n) (TangentSpace (model n)) x).symmL ℝ y =
      mfderiv 𝓘(ℝ, Eucl n) (model n) (extChartAt (model n) x).symm
        (extChartAt (model n) x y) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hy, tangentBundleCore_coordChange_achart]
  have ht : extChartAt (model n) x y ∈ (extChartAt (model n) x).target :=
    (extChartAt (model n) x).map_source (by simpa only [extChartAt_source] using hy)
  have hd := (chartSymmSmoothAt ht).mdifferentiableAt (by simp)
  simp only [mfderiv, hd, if_true, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.comp_id, id_eq,
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rw [(extChartAt (model n) x).left_inv (by simpa only [extChartAt_source] using hy)]
  exact (if_pos True.intro).symm

private theorem cotangentTriv_snd (x : K) (p : Cotangent n K)
    (hp : p.1 ∈ (chartAt (Eucl n) x).source) :
    (trivializationAt (Eucl n →L[ℝ] ℝ)
      (fun y : K => TangentSpace (model n) y →L[ℝ] Bundle.Trivial K ℝ y) x p).2 =
      p.2.comp (mfderiv 𝓘(ℝ, Eucl n) (model n) (extChartAt (model n) x).symm
        (extChartAt (model n) x p.1)) := by
  rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  change ((Bundle.Trivial.trivialization K ℝ).continuousLinearMapAt ℝ p.1).comp
    (p.2.comp ((trivializationAt (Eucl n) (TangentSpace (model n)) x).symmL ℝ p.1)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    tangentTriv_symmL x p.1 hp]
  rfl

private theorem jetChart_target (j : Jet n K) :
    (extChartAt (jetModel n) j).target =
      Set.univ ×ˢ ((extChartAt (model n) (jetBase j)).target ×ˢ Set.univ) := by
  rw [show jetModel n = 𝓘(ℝ).prod ((model n).prod 𝓘(ℝ, Eucl n →L[ℝ] ℝ)) from rfl,
    extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_target,
    FiberBundle.extChartAt_target, cotangentTriv_baseSet]
  change Set.univ ×ˢ (((extChartAt (model n) (jetBase j)).target ∩
    (extChartAt (model n) (jetBase j)).symm ⁻¹' (chartAt (Eucl n) (jetBase j)).source) ×ˢ
      Set.univ) = _
  rw [inter_eq_left.mpr]
  intro a ha
  rw [← extChartAt_source (model n) (jetBase j)]
  exact (extChartAt (model n) (jetBase j)).map_target ha

private theorem jetChart_fst (j : Jet n K) (a : JetE n) :
    ((extChartAt (jetModel n) j).symm a).1 = a.1 := by
  rw [show jetModel n = 𝓘(ℝ).prod ((model n).prod 𝓘(ℝ, Eucl n →L[ℝ] ℝ)) from rfl,
    extChartAt_prod, extChartAt_model_space_eq_id]
  rfl

private theorem jetChart_base (j : Jet n K) (a : JetE n)
    (ha : a ∈ (extChartAt (jetModel n) j).target) :
    jetBase ((extChartAt (jetModel n) j).symm a) =
      (extChartAt (model n) (jetBase j)).symm a.2.1 := by
  rw [jetChart_target] at ha
  rw [show jetModel n = 𝓘(ℝ).prod ((model n).prod 𝓘(ℝ, Eucl n →L[ℝ] ℝ)) from rfl,
    extChartAt_prod, extChartAt_model_space_eq_id, FiberBundle.extChartAt]
  let c := extChartAt (model n) (jetBase j)
  let e := trivializationAt (Eucl n →L[ℝ] ℝ)
    (fun y : K => TangentSpace (model n) y →L[ℝ] Bundle.Trivial K ℝ y) (jetBase j)
  change (e.toPartialEquiv.symm (c.symm a.2.1, a.2.2)).1 = c.symm a.2.1
  have hb : c.symm a.2.1 ∈ e.baseSet := by
    rw [show e.baseSet = _ from cotangentTriv_baseSet (jetBase j), ← extChartAt_source (model n)]
    exact c.map_target ha.2.1
  exact e.proj_symm_apply (e.mem_target.mpr hb)

private theorem jetBase_smooth : ContMDiff (jetModel n) (model n) ∞ (@jetBase n K _ _) :=
  (contMDiff_proj _).comp contMDiff_snd

set_option synthInstance.maxHeartbeats 100000 in
private theorem coordinateForm_jet (j : Jet n K) (a : JetE n)
    (ha : a ∈ (extChartAt (jetModel n) j).target) :
    coordinateForm (jetModel n) jetForm j a = jetCoordinateCovector n a := by
  let c := extChartAt (jetModel n) j
  let b := extChartAt (model n) (jetBase j)
  let y := c.symm a
  have ha' : a.2.1 ∈ b.target := by
    rw [jetChart_target] at ha
    exact ha.2.1
  have hyo : jetBase y ∈ (chartAt (Eucl n) (jetBase j)).source := by
    rw [show jetBase y = b.symm a.2.1 from jetChart_base j a ha, ← extChartAt_source (model n)]
    exact b.map_target ha'
  have hmem := (isOpen_extChartAt_target j).mem_nhds ha
  have hc : MDifferentiableAt 𝓘(ℝ, JetE n) (jetModel n) c.symm a :=
    (chartSymmSmoothAt ha).mdifferentiableAt (by simp)
  have hf : (Prod.fst ∘ ⇑c.symm) =ᶠ[𝓝 a] (Prod.fst : JetE n → ℝ) :=
    Filter.Eventually.of_forall (jetChart_fst j)
  have hg : (jetBase ∘ ⇑c.symm) =ᶠ[𝓝 a] (fun q : JetE n => b.symm q.2.1) :=
    Filter.eventually_of_mem hmem (fun q hq => jetChart_base j q hq)
  have hcoord : y.2.2.comp (mfderiv 𝓘(ℝ, Eucl n) (model n) b.symm a.2.1) = a.2.2 := by
    have hright := c.right_inv ha
    have hbase := jetChart_base j a ha
    have hb : b (jetBase y) = a.2.1 := by rw [show jetBase y = _ from hbase, b.right_inv ha']
    have htr := cotangentTriv_snd (jetBase j) y.2 hyo
    rw [show y.2.1 = jetBase y from rfl, hb] at htr
    have h := congrArg (fun q : JetE n => q.2.2) hright
    dsimp only [c] at h
    rw [show jetModel n = 𝓘(ℝ).prod ((model n).prod 𝓘(ℝ, Eucl n →L[ℝ] ℝ)) from rfl,
      extChartAt_prod, extChartAt_model_space_eq_id, FiberBundle.extChartAt] at h
    exact htr.symm.trans h
  have hfst : MDifferentiableAt (jetModel n) 𝓘(ℝ) (Prod.fst : Jet n K → ℝ) y :=
    (contMDiff_fst (n := ∞)).mdifferentiableAt (by simp)
  have hfirst : (mfderiv (jetModel n) 𝓘(ℝ) Prod.fst y).comp
      (mfderiv 𝓘(ℝ, JetE n) (jetModel n) c.symm a) =
      ContinuousLinearMap.fst ℝ ℝ (Eucl n × (Eucl n →L[ℝ] ℝ)) := by
    rw [← mfderiv_comp a hfst hc, hf.mfderiv_eq,
      mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.fst ℝ ℝ (Eucl n × (Eucl n →L[ℝ] ℝ))).fderiv
  let P : JetE n →L[ℝ] Eucl n :=
    (ContinuousLinearMap.fst ℝ (Eucl n) _).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have hsecond : (mfderiv (jetModel n) (model n) jetBase y).comp
      (mfderiv 𝓘(ℝ, JetE n) (jetModel n) c.symm a) =
      (mfderiv 𝓘(ℝ, Eucl n) (model n) b.symm a.2.1).comp P := by
    have hd := (chartSymmSmoothAt ha').mdifferentiableAt (by simp)
    have hP : MDifferentiableAt 𝓘(ℝ, JetE n) 𝓘(ℝ, Eucl n) P a := P.differentiableAt.mdifferentiableAt
    have hPd : mfderiv 𝓘(ℝ, JetE n) 𝓘(ℝ, Eucl n) P a = P := by rw [mfderiv_eq_fderiv, P.fderiv]
    rw [← mfderiv_comp a (jetBase_smooth.mdifferentiableAt (by simp)) hc, hg.mfderiv_eq]
    change mfderiv 𝓘(ℝ, JetE n) (model n) (⇑b.symm ∘ ⇑P) a = _
    rw [mfderiv_comp a hd hP, hPd]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  let dz : JetE n →L[ℝ] ℝ := (mfderiv (jetModel n) 𝓘(ℝ) Prod.fst y).comp
    (mfderiv 𝓘(ℝ, JetE n) (jetModel n) c.symm a)
  let dq : JetE n →L[ℝ] Eucl n := (mfderiv (jetModel n) (model n) jetBase y).comp
    (mfderiv 𝓘(ℝ, JetE n) (jetModel n) c.symm a)
  let p : Eucl n →L[ℝ] ℝ := y.2.2
  change dz v - p (dq v) = v.1 - a.2.2 (P v)
  have h₁ : dz v = v.1 := DFunLike.congr_fun hfirst v
  have h₂ : dq v = (mfderiv 𝓘(ℝ, Eucl n) (model n) b.symm a.2.1) (P v) :=
    DFunLike.congr_fun hsecond v
  have h₃ : p ((mfderiv 𝓘(ℝ, Eucl n) (model n) b.symm a.2.1) (P v)) = a.2.2 (P v) :=
    DFunLike.congr_fun hcoord (P v)
  rw [h₁, h₂, h₃]

private theorem jetCoordinateCovector_smooth :
    ContDiff ℝ ∞ (jetCoordinateCovector n) := by
  rw [contDiff_clm_apply_iff]
  intro v
  have h : ContDiff ℝ ∞ (fun a : JetE n => a.2.2) :=
    contDiff_snd.comp contDiff_snd
  exact contDiff_const.sub (h.clm_apply contDiff_const)

private theorem coordinateForm_jet_smooth (j : Jet n K) :
    ContDiffOn ℝ ∞ (coordinateForm (jetModel n) jetForm j) (extChartAt (jetModel n) j).target :=
  jetCoordinateCovector_smooth.contDiffOn.congr (coordinateForm_jet j)

end

private theorem coordinateForm_symplectization
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    (α : OneForm I M) (p : ℝ × M) (q : ℝ × E)
    (hq : q ∈ (extChartAt (𝓘(ℝ).prod I) p).target) :
    coordinateForm (𝓘(ℝ).prod I) (symplectizationPrimitive I α) p q = Real.exp q.1 •
      (coordinateForm I α p.2 q.2).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
  let J := 𝓘(ℝ).prod I
  let c := extChartAt I p.2
  let b := extChartAt J p
  have hbs : (⇑b.symm : ℝ × E → ℝ × M) = Prod.map id c.symm := by
    dsimp only [b, J, c]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hbt : b.target = Set.univ ×ˢ c.target := by
    dsimp only [b, J, c]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hc : q.2 ∈ c.target := (hbt ▸ hq).2
  have hd : mfderiv 𝓘(ℝ, ℝ × E) J b.symm q =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv 𝓘(ℝ, E) I c.symm q.2) := by
    rw [hbs]
    have h := mfderiv_prodMap
      (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := q.1))
      ((chartSymmSmoothAt hc).mdifferentiableAt (by simp))
    rw [mfderiv_id] at h
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  apply ContinuousLinearMap.ext
  intro v
  change symplectizationPrimitive I α (b.symm q) (mfderiv 𝓘(ℝ, ℝ × E) J b.symm q v) = _
  rw [hd, hbs]
  rfl

private theorem coordinateForm_symplectization_smooth
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    {α : OneForm I M}
    (hα : ∀ x, ContDiffOn ℝ ∞ (coordinateForm I α x) (extChartAt I x).target) (p : ℝ × M) :
    ContDiffOn ℝ ∞ (coordinateForm (𝓘(ℝ).prod I) (symplectizationPrimitive I α) p)
      (extChartAt (𝓘(ℝ).prod I) p).target := by
  have hbt : (extChartAt (𝓘(ℝ).prod I) p).target =
      Set.univ ×ˢ (extChartAt I p.2).target := by
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hβ := (hα p.2).comp contDiff_snd.contDiffOn
    (s := (extChartAt (𝓘(ℝ).prod I) p).target) (fun q hq => (hbt ▸ hq).2)
  exact ((Real.contDiff_exp.comp contDiff_fst).contDiffOn.smul
    (hβ.clm_comp contDiffOn_const)).congr (coordinateForm_symplectization α p)



section

variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]

private theorem opens_val_derivative {U : Opens M} (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E := by
  have hd := (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (x := x) (by simp)
  have heq : writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x)] with a ha
    change extChartAt I x ((extChartAt I x).symm a) = a
    exact (extChartAt I x).right_inv ha
  rw [mfderiv]
  simp only [hd, ModelWithCorners.range_eq_univ, fderivWithin_univ, heq.fderiv_eq, fderiv_id]
  exact if_pos True.intro

private noncomputable def extendOpen (A : Opens M) (f : A → N) (y : N) (x : M) : N := by
  classical
  exact if hx : x ∈ A then f ⟨x, hx⟩ else y

private theorem extendOpen_eq (A : Opens M) (f : A → N) (y : N) (x : A) :
    extendOpen A f y x.val = f x := by
  classical
  exact dif_pos x.property

private theorem extendOpen_smooth (A : Opens M) {f : A → N} (hf : ContMDiff I J ∞ f) (y : N) :
    ContMDiffOn I J ∞ (extendOpen A f y) A := by
  intro x hx
  let x' : A := ⟨x, hx⟩
  have he : (fun k : A => extendOpen A f y k.val) = f := funext (extendOpen_eq A f y)
  apply ContMDiffAt.contMDiffWithinAt
  exact (contMDiffAt_subtype_iff (x := x')).mp (by rw [he]; exact hf.contMDiffAt)

private theorem extendOpen_derivative (A : Opens M) {f : A → N} (hf : ContMDiff I J ∞ f)
    (y : N) (x : A) :
    mfderiv I J (extendOpen A f y) x.val = mfderiv I J f x := by
  have he : (extendOpen A f y ∘ (Subtype.val : A → M)) = f :=
    funext (extendOpen_eq A f y)
  have h := mfderiv_comp x
    (((extendOpen_smooth A hf y).contMDiffAt (A.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := I) (U := A) (n := ∞)).mdifferentiableAt (by simp))
  rw [he, opens_val_derivative] at h
  exact (h.trans (ContinuousLinearMap.comp_id _)).symm

private theorem coordinateForm_sub (α β : OneForm I M) (j : M) :
    coordinateForm I (fun x => α x - β x) j =
      fun a => coordinateForm I α j a - coordinateForm I β j a := by
  funext a
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem exteriorDerivative_sub {α β : OneForm I M} {j : M}
    (hα : DifferentiableAt ℝ (coordinateForm I α j) (extChartAt I j j))
    (hβ : DifferentiableAt ℝ (coordinateForm I β j) (extChartAt I j j))
    (v w : TangentSpace I j) :
    exteriorDerivative I (fun x => α x - β x) j v w =
      exteriorDerivative I α j v w - exteriorDerivative I β j v w := by
  let a := extChartAt I j j
  let d := mfderiv I 𝓘(ℝ, E) (extChartAt I j) j
  change fderiv ℝ (coordinateForm I (fun x => α x - β x) j) a (d v) (d w) -
    fderiv ℝ (coordinateForm I (fun x => α x - β x) j) a (d w) (d v) = _
  have h : fderiv ℝ (fun b => coordinateForm I α j b - coordinateForm I β j b) a =
      fderiv ℝ (coordinateForm I α j) a - fderiv ℝ (coordinateForm I β j) a := fderiv_sub hα hβ
  rw [coordinateForm_sub, h]
  change (fderiv ℝ (coordinateForm I α j) a (d v) (d w) - fderiv ℝ (coordinateForm I β j) a (d v) (d w)) -
      (fderiv ℝ (coordinateForm I α j) a (d w) (d v) - fderiv ℝ (coordinateForm I β j) a (d w) (d v)) =
    (fderiv ℝ (coordinateForm I α j) a (d v) (d w) - fderiv ℝ (coordinateForm I α j) a (d w) (d v)) -
      (fderiv ℝ (coordinateForm I β j) a (d v) (d w) - fderiv ℝ (coordinateForm I β j) a (d w) (d v))
  ring

private theorem exteriorDerivative_model (γ : E → E →L[ℝ] ℝ) (a v w : E) :
    exteriorDerivative 𝓘(ℝ, E) γ a v w = fderiv ℝ γ a v w - fderiv ℝ γ a w v := by
  let c := extChartAt 𝓘(ℝ, E) a
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c a
  change fderiv ℝ (coordinateForm 𝓘(ℝ, E) γ a) (c a) (D v) (D w) -
    fderiv ℝ (coordinateForm 𝓘(ℝ, E) γ a) (c a) (D w) (D v) = _
  have hc : c = PartialEquiv.refl E := extChartAt_model_space_eq_id ℝ a
  have hD : D = ContinuousLinearMap.id ℝ E := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c a = _
    rw [hc, PartialEquiv.refl_coe, mfderiv_id]
    rfl
  have hγ : coordinateForm 𝓘(ℝ, E) γ a = γ := by
    funext b
    change (γ (c.symm b)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm b) = γ b
    rw [hc, PartialEquiv.refl_symm, PartialEquiv.refl_coe, mfderiv_id]
    exact ContinuousLinearMap.comp_id _
  rw [hγ, hD, hc]
  rfl

private theorem closed_coordinateForm {β : OneForm I M} {S : Opens M}
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (coordinateForm I β j)
      ((extChartAt I j).target ∩ (extChartAt I j).symm ⁻¹' S))
    (hclosed : ∀ j ∈ S, ∀ v w, exteriorDerivative I β j v w = 0)
    (j : M) (a : E) (ha : a ∈ (extChartAt I j).target) (hS : (extChartAt I j).symm a ∈ S)
    (v w : E) :
    fderiv ℝ (coordinateForm I β j) a v w = fderiv ℝ (coordinateForm I β j) a w v := by
  let c := extChartAt I j
  let y := c.symm a
  let d := extChartAt I y
  let T := d.target ∩ d.symm ⁻¹' (S : Set M)
  have hT : IsOpen T := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) y).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target y) S.isOpen
  have hdT : d y ∈ T := by
    refine ⟨mem_extChartAt_target y, ?_⟩
    change d.symm (d y) ∈ S
    rwa [d.left_inv (mem_extChartAt_source y)]
  have hβ := ((hsmooth y).contDiffAt (hT.mem_nhds hdT)).differentiableAt (by simp)
  have he := exteriorDerivative_pullback_on (isOpen_extChartAt_target j)
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) j) a ha hβ v w
  change exteriorDerivative 𝓘(ℝ, E) (coordinateForm I β j) a v w =
    exteriorDerivative I β y _ _ at he
  rw [exteriorDerivative_model (coordinateForm I β j) a v w, hclosed y hS] at he
  exact sub_eq_zero.mp he

end


section

variable {n : ℕ} {K : Type*} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  [IsManifold (model n) ∞ K]

private noncomputable def scaleJet (t : ℝ) (j : Jet n K) : Jet n K :=
  (t * j.1, ⟨j.2.1, t • j.2.2⟩)

private def scaleJetCoord (t : ℝ) (a : JetE n) : JetE n :=
  (t * a.1, a.2.1, t • a.2.2)

private theorem scaleJet_one (j : Jet n K) : scaleJet 1 j = j := by
  rcases j with ⟨z, ⟨x, p⟩⟩
  simp [scaleJet]

private theorem scaleJet_zero (j : Jet n K) : scaleJet 0 j = zeroJet (jetBase j) := by
  simp [scaleJet, zeroJet, jetBase]
  rfl

private theorem scaleJet_zeroJet (t : ℝ) (x : K) : scaleJet t (zeroJet (n := n) x) = zeroJet x := by
  have h : t • (0 : TangentSpace (model n) x →L[ℝ] Bundle.Trivial K ℝ x) = 0 := smul_zero _
  change (t * 0, (⟨x, t • (0 : TangentSpace (model n) x →L[ℝ] Bundle.Trivial K ℝ x)⟩ : Cotangent n K)) = _
  rw [mul_zero, h]
  rfl

private theorem jetChart_apply (j k : Jet n K) :
    extChartAt (jetModel n) j k =
      (k.1, extChartAt (model n) (jetBase j) (jetBase k),
        (trivializationAt (Eucl n →L[ℝ] ℝ)
          (fun y : K => TangentSpace (model n) y →L[ℝ] Bundle.Trivial K ℝ y) (jetBase j) k.2).2) := by
  rw [show jetModel n = 𝓘(ℝ).prod ((model n).prod 𝓘(ℝ, Eucl n →L[ℝ] ℝ)) from rfl,
    extChartAt_prod, extChartAt_model_space_eq_id, FiberBundle.extChartAt]
  rfl

private theorem jetChart_source (j : Jet n K) :
    (extChartAt (jetModel n) j).source =
      jetBase ⁻¹' (chartAt (Eucl n) (jetBase j)).source := by
  rw [show jetModel n = 𝓘(ℝ).prod ((model n).prod 𝓘(ℝ, Eucl n →L[ℝ] ℝ)) from rfl,
    extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_source, FiberBundle.extChartAt]
  ext k
  let e := trivializationAt (Eucl n →L[ℝ] ℝ)
    (fun y : K => TangentSpace (model n) y →L[ℝ] Bundle.Trivial K ℝ y) (jetBase j)
  let c := extChartAt (model n) (jetBase j)
  change (True ∧ k.2 ∈ e.source ∩ e ⁻¹' (c.source ×ˢ Set.univ)) ↔
    jetBase k ∈ (chartAt (Eucl n) (jetBase j)).source
  rw [true_and]
  have h : k.2 ∈ e.source ↔ jetBase k ∈ (chartAt (Eucl n) (jetBase j)).source := by
    rw [e.mem_source, show e.baseSet = _ from cotangentTriv_baseSet (jetBase j)]
    rfl
  exact ⟨fun hk => h.mp hk.1, fun hk => ⟨h.mpr hk, by
    change (e.toOpenPartialHomeomorph k.2).1 ∈ c.source ∧ True
    rw [e.proj_toFun k.2 (h.mpr hk), show c.source = _ from extChartAt_source (model n) (jetBase j)]
    exact ⟨hk, trivial⟩⟩⟩

private theorem jetChart_scaleJet (j k : Jet n K) (hk : k ∈ (extChartAt (jetModel n) j).source)
    (t : ℝ) :
    extChartAt (jetModel n) j (scaleJet t k) = scaleJetCoord t (extChartAt (jetModel n) j k) := by
  rw [jetChart_source] at hk
  let e := trivializationAt (Eucl n →L[ℝ] ℝ)
    (fun y : K => TangentSpace (model n) y →L[ℝ] Bundle.Trivial K ℝ y) (jetBase j)
  have hb : k.2.1 ∈ e.baseSet := by
    rw [show e.baseSet = _ from cotangentTriv_baseSet (jetBase j)]
    exact hk
  rw [jetChart_apply, jetChart_apply]
  change (t * k.1, extChartAt (model n) (jetBase j) (jetBase k), (e ⟨k.2.1, t • k.2.2⟩).2) =
    (t * k.1, extChartAt (model n) (jetBase j) (jetBase k), t • (e k.2).2)
  have h₁ := e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb (t • k.2.2)
  have h₂ := e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb k.2.2
  have he : (e ⟨k.2.1, t • k.2.2⟩).2 = t • (e k.2).2 := by
    change (e ⟨k.2.1, t • k.2.2⟩).2 = t • (e ⟨k.2.1, k.2.2⟩).2
    rw [← h₁, ← h₂, map_smul]
  rw [he]

private theorem jetChartSymm_scaleJet (j : Jet n K) (a : JetE n)
    (ha : a ∈ (extChartAt (jetModel n) j).target) (t : ℝ) :
    (extChartAt (jetModel n) j).symm (scaleJetCoord t a) =
      scaleJet t ((extChartAt (jetModel n) j).symm a) := by
  let c := extChartAt (jetModel n) j
  have hk : c.symm a ∈ c.source := c.map_target ha
  have ht : scaleJet t (c.symm a) ∈ c.source := by
    rw [show c.source = _ from jetChart_source j] at hk ⊢
    exact hk
  have heq := jetChart_scaleJet j (c.symm a) hk t
  change c (scaleJet t (c.symm a)) = scaleJetCoord t (c (c.symm a)) at heq
  rw [c.right_inv ha] at heq
  rw [← heq, c.left_inv ht]

private theorem scaleJet_continuous : Continuous (fun p : ℝ × Jet n K => scaleJet p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let c := extChartAt (jetModel n) p.2
  have hscale : Continuous (fun q : ℝ × JetE n => scaleJetCoord q.1 q.2) :=
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hcp : ContinuousAt c p.2 := (chartSmoothAt (mem_extChartAt_source p.2)).continuousAt
  have hg : ContinuousAt (fun q : ℝ × Jet n K => scaleJetCoord q.1 (c q.2)) p :=
    hscale.continuousAt.comp (continuous_fst.continuousAt.prodMk (hcp.comp continuous_snd.continuousAt))
  have hct (q : Jet n K) (hq : q ∈ c.source) (t : ℝ) : scaleJet t q ∈ c.source := by
    rw [show c.source = _ from jetChart_source p.2] at hq ⊢
    exact hq
  have hcpt : scaleJetCoord p.1 (c p.2) ∈ c.target := by
    rw [← jetChart_scaleJet p.2 p.2 (mem_extChartAt_source p.2)]
    exact c.map_source (hct p.2 (mem_extChartAt_source p.2) p.1)
  have hcS : c.source ∈ 𝓝 p.2 := extChartAt_source_mem_nhds (I := jetModel n) p.2
  have hcs : ContinuousAt c.symm (scaleJetCoord p.1 (c p.2)) :=
    (chartSymmSmoothAt (I := jetModel n) hcpt).continuousAt
  have hcomp : ContinuousAt (⇑c.symm ∘ fun q : ℝ × Jet n K => scaleJetCoord q.1 (c q.2)) p :=
    hcs.comp_of_eq hg rfl
  apply hcomp.congr
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hcS] with q hq
  change c.symm (scaleJetCoord q.1 (c q.2)) = scaleJet q.1 q.2
  rw [← jetChart_scaleJet p.2 q.2 hq, c.left_inv (hct q.2 hq q.1)]

private def radialJetDomain (S : Opens (Jet n K)) : Opens (Jet n K) :=
  ⟨{ j | ∀ t ∈ Icc (0 : ℝ) 1, scaleJet t j ∈ S }, by
    apply isOpen_iff_mem_nhds.mpr
    intro j hj
    have he : ({j} : Set (Jet n K)) ×ˢ Icc (0 : ℝ) 1 ⊆
        (fun p : Jet n K × ℝ => scaleJet p.2 p.1) ⁻¹' S := by
      rintro ⟨k, t⟩ ⟨hk, ht⟩
      obtain rfl := mem_singleton_iff.mp hk
      exact hj t ht
    obtain ⟨A, B, hA, _, hjA, hIB, hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
      (S.isOpen.preimage (scaleJet_continuous.comp continuous_swap)) he
    exact Filter.mem_of_superset (hA.mem_nhds (hjA (mem_singleton j)))
      (fun k hk t ht => hAB (a := (k, t)) ⟨hk, hIB ht⟩)⟩

end


section

variable {n : ℕ} {K : Type*} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  [IsManifold (model n) ∞ K]

private noncomputable def jetRadialProj (n : ℕ) : JetE n →L[ℝ] JetE n :=
  (ContinuousLinearMap.fst ℝ ℝ (Eucl n × (Eucl n →L[ℝ] ℝ))).prod
    ((0 : JetE n →L[ℝ] Eucl n).prod
      ((ContinuousLinearMap.snd ℝ (Eucl n) (Eucl n →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Eucl n × (Eucl n →L[ℝ] ℝ)))))

private theorem jetRadialProj_apply (a : JetE n) :
    jetRadialProj n a = (a.1, 0, a.2.2) := rfl

private theorem scaleJetCoord_affine (a : JetE n) (t : ℝ) :
    scaleJetCoord t a = a + (t - 1) • jetRadialProj n a := by
  rw [jetRadialProj_apply]
  apply Prod.ext
  · change t * a.1 = a.1 + (t - 1) * a.1
    ring
  · apply Prod.ext
    · change a.2.1 = a.2.1 + (t - 1) • (0 : Eucl n)
      simp
    · change t • a.2.2 = a.2.2 + (t - 1) • a.2.2
      calc
        t • a.2.2 = (1 + (t - 1)) • a.2.2 := by rw [show 1 + (t - 1) = t by ring]
        _ = _ := by rw [add_smul, one_smul]

private noncomputable def radialJetIntegral (β : OneForm (jetModel n) (Jet n K)) (j : Jet n K) : ℝ :=
  ∫ t in (0 : ℝ)..1, β (scaleJet t j)
    (mfderiv 𝓘(ℝ) (jetModel n) (fun s : ℝ => scaleJet s j) t 1)

private theorem radialJetIntegral_coordinates (β : OneForm (jetModel n) (Jet n K))
    (j : Jet n K) (a : JetE n) (ha : a ∈ (extChartAt (jetModel n) j).target) :
    radialJetIntegral β ((extChartAt (jetModel n) j).symm a) =
      ∫ t in (0 : ℝ)..1, coordinateForm (jetModel n) β j (a + (t - 1) • jetRadialProj n a)
        (jetRadialProj n a) := by
  unfold radialJetIntegral
  apply intervalIntegral.integral_congr
  intro t _
  let c := extChartAt (jetModel n) j
  let u := c.symm a
  let B := jetRadialProj n
  let R := fun s : ℝ => scaleJetCoord s a
  have hr : R t ∈ c.target := by
    have h := ha
    rw [show c.target = _ from jetChart_target j] at h ⊢
    exact h
  have heq : (fun s : ℝ => scaleJet s u) = ⇑c.symm ∘ R :=
    funext (fun s => (jetChartSymm_scaleJet j a ha s).symm)
  let L : ℝ →L[ℝ] JetE n := (ContinuousLinearMap.id ℝ ℝ).smulRight (B a)
  have hLf : HasFDerivAt R L t := by
    have h := L.hasFDerivAt (x := t)
    refine (h.const_add (a - B a)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro s
    rw [show R s = _ from scaleJetCoord_affine a s]
    change a + (s - 1) • B a = a - B a + s • B a
    have hs : (s - 1) • B a = s • B a - (1 : ℝ) • B a := sub_smul s 1 (B a)
    rw [hs, one_smul]
    abel
  have hd : mfderiv 𝓘(ℝ) (jetModel n) (fun s : ℝ => scaleJet s u) t =
      (mfderiv 𝓘(ℝ, JetE n) (jetModel n) c.symm (R t)).comp L := by
    rw [heq, mfderiv_comp t ((chartSymmSmoothAt (I := jetModel n) hr).mdifferentiableAt (by simp))
      hLf.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hLf.fderiv]
    rfl
  change β (scaleJet t u) (mfderiv 𝓘(ℝ) (jetModel n) (fun s : ℝ => scaleJet s u) t 1) = _
  rw [hd, ← jetChartSymm_scaleJet j a ha t]
  change _ = coordinateForm (jetModel n) β j (a + (t - 1) • jetRadialProj n a) (jetRadialProj n a)
  rw [← scaleJetCoord_affine]
  have hL : L (1 : ℝ) = B a := one_smul ℝ _
  change β (c.symm (R t)) ((mfderiv 𝓘(ℝ, JetE n) (jetModel n) c.symm (R t)) (L 1)) = _
  rw [hL]
  rfl

private theorem radialJetIntegral_primitive (S : Opens (Jet n K))
    (β : OneForm (jetModel n) (Jet n K))
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (coordinateForm (jetModel n) β j)
      ((extChartAt (jetModel n) j).target ∩ (extChartAt (jetModel n) j).symm ⁻¹' S))
    (hclosed : ∀ (j : Jet n K) (a : JetE n),
      a ∈ (extChartAt (jetModel n) j).target → (extChartAt (jetModel n) j).symm a ∈ S →
      ∀ v w, fderiv ℝ (coordinateForm (jetModel n) β j) a v w =
        fderiv ℝ (coordinateForm (jetModel n) β j) a w v)
    (hzero : ∀ x : K, β (zeroJet x) = 0) :
    ContMDiffOn (jetModel n) 𝓘(ℝ) ∞ (radialJetIntegral β) (radialJetDomain S) ∧
      (∀ j ∈ radialJetDomain S, HasMFDerivAt (jetModel n) 𝓘(ℝ) (radialJetIntegral β) j (β j)) ∧
      (∀ x : K, radialJetIntegral β (zeroJet x) = 0) := by
  have hlocal (j : Jet n K) (hj : j ∈ radialJetDomain S) :
      ContMDiffAt (jetModel n) 𝓘(ℝ) ∞ (radialJetIntegral β) j ∧
      HasMFDerivAt (jetModel n) 𝓘(ℝ) (radialJetIntegral β) j (β j) := by
    let c := extChartAt (jetModel n) j
    let S' := c.target ∩ c.symm ⁻¹' (S : Set (Jet n K))
    let T' := c.target ∩ c.symm ⁻¹' (radialJetDomain S : Set (Jet n K))
    have hc := (contMDiffOn_extChartAt_symm (I := jetModel n) (n := ∞) j).continuousOn
    have hS' : IsOpen S' := hc.isOpen_inter_preimage (isOpen_extChartAt_target j) S.isOpen
    have hT' : IsOpen T' := hc.isOpen_inter_preimage (isOpen_extChartAt_target j) (radialJetDomain S).isOpen
    have hmem : c j ∈ T' := by
      refine ⟨mem_extChartAt_target j, ?_⟩
      change c.symm (c j) ∈ radialJetDomain S
      rwa [c.left_inv (mem_extChartAt_source j)]
    let γ := coordinateForm (jetModel n) β j
    have hseg (a : JetE n) (ha : a ∈ T') (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        a + (t - 1) • jetRadialProj n a ∈ S' := by
      rw [← scaleJetCoord_affine]
      refine ⟨?_, ?_⟩
      · have h := ha.1
        rw [show c.target = _ from jetChart_target j] at h ⊢
        exact h
      · change c.symm (scaleJetCoord t a) ∈ S
        rw [jetChartSymm_scaleJet j a ha.1]
        exact ha.2 t ht
    have hγzero (a : JetE n) (ha : a ∈ T') : γ (a - jetRadialProj n a) = 0 := by
      have he : a - jetRadialProj n a = scaleJetCoord 0 a := by
        rw [scaleJetCoord_affine]
        have hz : (0 - 1 : ℝ) • jetRadialProj n a = -jetRadialProj n a := by
          calc
            _ = (-1 : ℝ) • jetRadialProj n a := congrArg (fun s : ℝ => s • jetRadialProj n a) (zero_sub 1)
            _ = _ := neg_one_smul ℝ (jetRadialProj n a)
        rw [hz]
        exact sub_eq_add_neg ..
      have hcz : c.symm (scaleJetCoord 0 a) = zeroJet (jetBase (c.symm a)) := by
        rw [jetChartSymm_scaleJet j a ha.1, scaleJet_zero]
      rw [he]
      change (β (c.symm (scaleJetCoord 0 a))).comp _ = _
      rw [hcz, hzero]
      apply ContinuousLinearMap.ext
      intro v
      rfl
    let f := fun a : JetE n =>
      ∫ t in (0 : ℝ)..1, γ (a + (t - 1) • jetRadialProj n a) (jetRadialProj n a)
    have ⟨hs, hd, _⟩ := radialPrimitive_smooth hS' hT' (hsmooth j)
      (fun a ha => hclosed j a ha.1 ha.2) (jetRadialProj n) hγzero hseg
    change ContDiffOn ℝ ∞ f T' at hs
    have hs' := (hs.contDiffAt (hT'.mem_nhds hmem)).contMDiffAt
    have hC := chartSmoothAt (mem_extChartAt_source (I := jetModel n) j)
    have heq : radialJetIntegral β =ᶠ[𝓝 j] (f ∘ ⇑c) := by
      have hsource : c.source ∈ 𝓝 j := extChartAt_source_mem_nhds (I := jetModel n) j
      filter_upwards [hsource] with k hk
      have h := radialJetIntegral_coordinates β j (c k) (c.map_source hk)
      change radialJetIntegral β (c.symm (c k)) = f (c k) at h
      rwa [c.left_inv hk] at h
    have hd' := (hd (c j) hmem).hasMFDerivAt.comp j (hC.mdifferentiableAt (by simp)).hasMFDerivAt
    refine ⟨(hs'.comp j hC).congr_of_eventuallyEq heq, ?_⟩
    have hmap : (γ (c j)).comp (mfderiv (jetModel n) 𝓘(ℝ, JetE n) c j) = β j := by
      change (β (c.symm (c j))).comp ((mfderiv 𝓘(ℝ, JetE n) (jetModel n) c.symm (c j)).comp
        (mfderiv (jetModel n) 𝓘(ℝ, JetE n) c j)) = β j
      rw [chartInverseDerivative (mem_extChartAt_source (I := jetModel n) j), c.left_inv (mem_extChartAt_source j)]
      exact ContinuousLinearMap.comp_id _
    change HasMFDerivAt (jetModel n) 𝓘(ℝ) (f ∘ ⇑c) j
      ((γ (c j)).comp (mfderiv (jetModel n) 𝓘(ℝ, JetE n) c j)) at hd'
    rw [hmap] at hd'
    exact hd'.congr_of_eventuallyEq heq
  refine ⟨fun j hj => (hlocal j hj).1.contMDiffWithinAt, fun j hj => (hlocal j hj).2, ?_⟩
  intro x
  unfold radialJetIntegral
  calc
    _ = ∫ _ : ℝ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t _
      have hz : β (scaleJet t (zeroJet (n := n) x)) = 0 := by rw [scaleJet_zeroJet, hzero]
      change β (scaleJet t (zeroJet (n := n) x)) _ = (0 : ℝ)
      rw [hz]
      rfl
    _ = 0 := by simp

end


private theorem symplectizationForm_vertical
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} (α : OneForm I M) (p : ℝ × M) (v : ℝ × E) :
    symplectizationForm I α p (1, 0) v = symplectizationPrimitive I α p v := by
  let c := extChartAt I p.2
  let d := fderiv ℝ (coordinateForm I α p.2) (c p.2)
  let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) c p.2
  change Real.exp p.1 *
    (1 * α p.2 v.2 - v.1 * α p.2 0 + (d (D 0) (D v.2) - d (D v.2) (D 0))) =
    Real.exp p.1 * α p.2 v.2
  have hD : D (0 : E) = 0 := D.map_zero
  have hd : d (0 : E) = 0 := d.map_zero
  rw [hD, hd]
  change Real.exp p.1 * (1 * α p.2 v.2 - v.1 * α p.2 0 + (0 - d (D v.2) 0)) = _
  simp only [one_mul, map_zero, mul_zero, sub_zero, zero_sub, neg_zero, add_zero]

section

variable {n : ℕ} {K Y : Type*} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  [TopologicalSpace Y] [ChartedSpace (Eucl (2 * n + 1)) Y]
  [IsManifold (model n) ∞ K] [IsManifold (model (2 * n + 1)) ∞ Y]
  {lambdaY : OneForm (model (2 * n + 1)) Y} {i : K → Y}
  {A : Opens (ℝ × Jet n K)} {V : Opens (ℝ × Y)}


private noncomputable def chartAmbient (W : WeinsteinChart lambdaY i A V) (y₀ : Y) :
    ℝ × Jet n K → ℝ × Y :=
  extendOpen A (fun p => (W.map p).val) (0, y₀)

private theorem chartAmbient_eq (W : WeinsteinChart lambdaY i A V) (y₀ : Y)
    (p : A) : chartAmbient W y₀ p.val = (W.map p).val :=
  extendOpen_eq A _ _ p

private theorem chartAmbient_smooth (W : WeinsteinChart lambdaY i A V) (y₀ : Y) :
    ContMDiffOn (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) ∞ (chartAmbient W y₀) A :=
  extendOpen_smooth A (contMDiff_subtype_val.comp W.map.contMDiff) _

private theorem chartAmbient_zero (W : WeinsteinChart lambdaY i A V) (y₀ : Y) (t : ℝ) (x : K) :
    chartAmbient W y₀ (t, zeroJet x) = (t, i x) :=
  (chartAmbient_eq W y₀ ⟨_, W.memSource t x⟩).trans (W.onZeroSection t x)

private theorem chartAmbient_preserves (W : WeinsteinChart lambdaY i A V) (y₀ : Y)
    (z : ℝ × Jet n K) (hz : z ∈ A) (v w : ℝ × JetE n) :
    let D := mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) (chartAmbient W y₀) z
    symplectizationForm (model (2 * n + 1)) lambdaY (chartAmbient W y₀ z) (D v) (D w) =
      symplectizationForm (jetModel n) jetForm z v w := by
  let p : A := ⟨z, hz⟩
  have hd := extendOpen_derivative A (contMDiff_subtype_val.comp W.map.contMDiff) (0, y₀) p
  change mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) (chartAmbient W y₀) z =
    mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) (fun q : A => (W.map q).val) p at hd
  have h := W.preservesForm p v w
  rw [opens_val_derivative (I := (𝓘(ℝ).prod (jetModel n)))] at h
  change symplectizationForm (model (2 * n + 1)) lambdaY (chartAmbient W y₀ z)
    (mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) (chartAmbient W y₀) z v)
    (mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) (chartAmbient W y₀) z w) = _
  have hp : chartAmbient W y₀ z = (W.map p).val := chartAmbient_eq W y₀ p
  rw [hd, hp]
  exact h

private theorem chartAmbient_vertical (W : WeinsteinChart lambdaY i A V) (y₀ : Y) (t : ℝ) (x : K) :
    mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) (chartAmbient W y₀) (t, zeroJet x) (1, 0) = (1, 0) := by
  have hf : (chartAmbient W y₀ ∘ fun s : ℝ => (s, zeroJet x)) = fun s : ℝ => (s, i x) :=
    funext (fun s => chartAmbient_zero W y₀ s x)
  have hD := ((chartAmbient_smooth W y₀).contMDiffAt
    (A.isOpen.mem_nhds (W.memSource t x))).mdifferentiableAt (by simp)
  have hι' : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod (jetModel n)) ∞ (fun s : ℝ => (s, zeroJet (n := n) x)) :=
    contMDiff_id.prodMk contMDiff_const
  have hι := hι'.mdifferentiableAt (x := t) (by simp)
  have h := mfderiv_comp t hD hι
  rw [hf, mfderiv_prod_left, mfderiv_prod_left] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

private noncomputable def sliceAmbient (W : WeinsteinChart lambdaY i A V) (y₀ : Y) :
    Jet n K → ℝ × Y :=
  chartAmbient W y₀ ∘ fun j => (0, j)

private theorem sliceAmbient_smooth (W : WeinsteinChart lambdaY i A V) (y₀ : Y) :
    ContMDiffOn (jetModel n) (𝓘(ℝ).prod (model (2 * n + 1))) ∞ (sliceAmbient W y₀) (zeroTimeSlice A) :=
  (chartAmbient_smooth W y₀).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ h => h)

private theorem sliceAmbient_derivative (W : WeinsteinChart lambdaY i A V) (y₀ : Y)
    (j : Jet n K) (hj : j ∈ zeroTimeSlice A) (v : JetE n) :
    mfderiv (jetModel n) (𝓘(ℝ).prod (model (2 * n + 1))) (sliceAmbient W y₀) j v =
      mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) (chartAmbient W y₀) (0, j) (0, v) := by
  have hD := ((chartAmbient_smooth W y₀).contMDiffAt
    (A.isOpen.mem_nhds hj)).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (jetModel n) (𝓘(ℝ).prod (jetModel n)) (fun k : Jet n K => ((0 : ℝ), k)) j :=
    (contMDiff_const.prodMk (contMDiff_id (I := (jetModel n))) (n := ∞)).mdifferentiableAt (by simp)
  unfold sliceAmbient
  rw [mfderiv_comp j hD hι, mfderiv_prod_right]
  rfl

private noncomputable def chartDifference (W : WeinsteinChart lambdaY i A V) (y₀ : Y) :
    OneForm (jetModel n) (Jet n K) :=
  fun j => pullForm (jetModel n) (𝓘(ℝ).prod (model (2 * n + 1))) (sliceAmbient W y₀) (symplectizationPrimitive (model (2 * n + 1)) lambdaY) j - jetForm j

private theorem chartDifference_zero (W : WeinsteinChart lambdaY i A V) (y₀ : Y) (x : K) :
    chartDifference W y₀ (zeroJet x) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have h := chartAmbient_preserves W y₀ (0, zeroJet x) (W.memSource 0 x) (1, 0) (0, v)
  dsimp only at h
  rw [chartAmbient_vertical W y₀ 0 x] at h
  have hLeft := symplectizationForm_vertical (I := model (2 * n + 1)) lambdaY
    (chartAmbient W y₀ (0, zeroJet x))
    (mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1))) (chartAmbient W y₀) (0, zeroJet x) (0, v))
  have hRight := symplectizationForm_vertical (I := jetModel n) jetForm (0, zeroJet x) (0, v)
  simp only [chartDifference, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply]
  apply sub_eq_zero.mpr
  change symplectizationPrimitive (model (2 * n + 1)) lambdaY (sliceAmbient W y₀ (zeroJet x))
    (mfderiv (jetModel n) (𝓘(ℝ).prod (model (2 * n + 1))) (sliceAmbient W y₀) (zeroJet x) v) = jetForm (zeroJet x) v
  have hr : symplectizationPrimitive (jetModel n) jetForm (0, zeroJet x) (0, v) =
      jetForm (zeroJet x) v := by
    change Real.exp 0 * jetForm (zeroJet x) v = _
    rw [Real.exp_zero, one_mul]
  have hd := sliceAmbient_derivative W y₀ _ (W.memSource 0 x) v
  exact (congrArg (fun u : ℝ × Eucl (2 * n + 1) =>
    symplectizationPrimitive (model (2 * n + 1)) lambdaY (sliceAmbient W y₀ (zeroJet x)) u) hd).trans
    (hLeft.symm.trans (h.trans (hRight.trans hr)))

end


section

variable {n : ℕ} {K Y : Type*} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  [TopologicalSpace Y] [ChartedSpace (Eucl (2 * n + 1)) Y]
  [IsManifold (model n) ∞ K] [IsManifold (model (2 * n + 1)) ∞ Y]
  {lambdaY : OneForm (model (2 * n + 1)) Y} {i : K → Y}
  {A : Opens (ℝ × Jet n K)} {V : Opens (ℝ × Y)}

private theorem chartDifference_primitive (W : WeinsteinChart lambdaY i A V) (y₀ : Y)
    (hContact : IsContactForm (model (2 * n + 1)) lambdaY) :
    ∃ (S : Opens (Jet n K)) (f : Jet n K → ℝ),
      (∀ x : K, zeroJet x ∈ S ∧ f (zeroJet x) = 0) ∧ S ≤ zeroTimeSlice A ∧
      ContMDiffOn (jetModel n) 𝓘(ℝ) ∞ f S ∧
      ∀ j ∈ S, HasMFDerivAt (jetModel n) 𝓘(ℝ) f j (chartDifference W y₀ j) := by
  let S := zeroTimeSlice A
  let α := symplectizationPrimitive (model (2 * n + 1)) lambdaY
  let P := pullForm (jetModel n) (𝓘(ℝ).prod (model (2 * n + 1))) (sliceAmbient W y₀) α
  have hY (y : Y) := smoothCoordinateForm hContact.1 y
  have hSY (p : ℝ × Y) := (coordinateForm_symplectization_smooth hY p).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  have hP := pullForm_coordinates_smooth S.isOpen (sliceAmbient_smooth W y₀) hSY
  have hβ (j : Jet n K) : ContDiffOn ℝ ∞ (coordinateForm (jetModel n) (chartDifference W y₀) j)
      ((extChartAt (jetModel n) j).target ∩ (extChartAt (jetModel n) j).symm ⁻¹' S) := by
    unfold chartDifference
    rw [coordinateForm_sub]
    exact (hP j).sub ((coordinateForm_jet_smooth j).mono inter_subset_left)
  have hclosed (j : Jet n K) (hj : j ∈ S) (v w : TangentSpace (jetModel n) j) :
      exteriorDerivative (jetModel n) (chartDifference W y₀) j v w = 0 := by
    let c := extChartAt (jetModel n) j
    let T := c.target ∩ c.symm ⁻¹' (S : Set (Jet n K))
    have hT : IsOpen T := (contMDiffOn_extChartAt_symm (I := jetModel n) (n := ∞) j).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target j) S.isOpen
    have hc : c j ∈ T := by
      refine ⟨mem_extChartAt_target j, ?_⟩
      change c.symm (c j) ∈ S
      rwa [c.left_inv (mem_extChartAt_source j)]
    have hdP := ((hP j).contDiffAt (hT.mem_nhds hc)).differentiableAt (by simp)
    have hdjet := ((coordinateForm_jet_smooth j).contDiffAt
      ((isOpen_extChartAt_target j).mem_nhds (mem_extChartAt_target j))).differentiableAt (by simp)
    have hdY := ((hY (sliceAmbient W y₀ j).2).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _))).differentiableAt (by simp)
    unfold chartDifference
    rw [exteriorDerivative_sub hdP hdjet, sub_eq_zero]
    change exteriorDerivative (jetModel n) P j v w = _
    rw [exteriorDerivative_pullback_on S.isOpen (sliceAmbient_smooth W y₀) j hj
      ((hSY (sliceAmbient W y₀ j)).differentiableAt (by simp))]
    let D := mfderiv (jetModel n) (𝓘(ℝ).prod (model (2 * n + 1))) (sliceAmbient W y₀) j
    have hext := exteriorDerivative_symplectization (α := lambdaY) (sliceAmbient W y₀ j) hdY (D v) (D w)
    rw [hext]
    rw [sliceAmbient_derivative W y₀ j hj v, sliceAmbient_derivative W y₀ j hj w]
    change symplectizationForm (model (2 * n + 1)) lambdaY (chartAmbient W y₀ (0, j)) _ _ = _
    have he := chartAmbient_preserves W y₀ (0, j) hj (0, v) (0, w)
    dsimp only at he
    rw [he]
    unfold symplectizationForm
    simp only [Real.exp_zero, one_mul, zero_mul, sub_self, zero_add]
  obtain ⟨hf, hdf, hfzero⟩ := radialJetIntegral_primitive S (chartDifference W y₀)
    hβ (closed_coordinateForm hβ hclosed) (chartDifference_zero W y₀)
  refine ⟨radialJetDomain S, radialJetIntegral (chartDifference W y₀), ?_, ?_, hf, hdf⟩
  · intro x
    refine ⟨fun t _ => ?_, hfzero x⟩
    rw [scaleJet_zeroJet]
    exact W.memSource 0 x
  · intro j hj
    have h := hj 1 (right_mem_Icc.mpr zero_le_one)
    rwa [scaleJet_one] at h

end


section

variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]

private theorem chartLocalInverse {f : M → N} {S : Opens M} {x : M} (hx : x ∈ S)
    (hf : ContMDiffOn I J ∞ f S)
    (hd : Function.Bijective (mfderiv I J f x)) :
    ∃ (T : Opens N) (g : N → M), f x ∈ T ∧ MapsTo g T S ∧
      RightInvOn g f T ∧ ContMDiffAt J I ∞ g (f x) := by
  let c := extChartAt I x
  let d := extChartAt J (f x)
  let a := c x
  let b := d (f x)
  let φ := ⇑d ∘ f ∘ ⇑c.symm
  have ha : a ∈ c.target := mem_extChartAt_target x
  have hca : c.symm a = x := c.left_inv (mem_extChartAt_source x)
  have hb : b ∈ d.target := mem_extChartAt_target (f x)
  have hφa : φ a = b := by simp only [φ, Function.comp_apply, hca, b]
  have hc := chartSymmSmoothAt (I := I) ha
  have hd' := chartSmoothAt (I := J) (mem_extChartAt_source (f x))
  have hf' := hf.contMDiffAt (S.isOpen.mem_nhds hx)
  have hfc : ContMDiffAt I J ∞ f (c.symm a) := hca ▸ hf'
  have hdc : ContMDiffAt J 𝓘(ℝ, F) ∞ d (f (c.symm a)) := by rwa [hca]
  have hφm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ a := hdc.comp a (hfc.comp a hc)
  have hφ := hφm.contDiffAt
  let Dc : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I c.symm a
  let Dd : F →L[ℝ] F := mfderiv J 𝓘(ℝ, F) d (f x)
  have hDc : Function.Surjective Dc := by
    intro u
    refine ⟨mfderiv I 𝓘(ℝ, E) c x u, ?_⟩
    exact DFunLike.congr_fun (chartInverseDerivative (mem_extChartAt_source (I := I) x)) u
  have hDd : Function.Injective Dd := by
    intro u v huv
    have he := chartInverseDerivative (mem_extChartAt_source (I := J) (f x))
    exact (DFunLike.congr_fun he u).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, F) J d.symm b) huv).trans (DFunLike.congr_fun he v))
  have hder : fderiv ℝ φ a = Dd.comp ((mfderiv I J f x).comp Dc) := by
    rw [← mfderiv_eq_fderiv, show φ = ⇑d ∘ (f ∘ ⇑c.symm) from rfl,
      mfderiv_comp a (hdc.mdifferentiableAt (by simp)) ((hfc.comp a hc).mdifferentiableAt (by simp)),
      mfderiv_comp a (hfc.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)), Function.comp_apply, hca]
    rfl
  have hDc' : Function.Bijective Dc :=
    ⟨(LinearMap.injective_iff_surjective (f := Dc.toLinearMap)).mpr hDc, hDc⟩
  have hDd' : Function.Bijective Dd :=
    ⟨hDd, (LinearMap.injective_iff_surjective (f := Dd.toLinearMap)).mp hDd⟩
  have hbiv : Function.Bijective (fderiv ℝ φ a) := by
    rw [hder]
    exact hDd'.comp (hd.comp hDc')
  let D : E ≃L[ℝ] F := (LinearEquiv.ofBijective (fderiv ℝ φ a).toLinearMap hbiv).toContinuousLinearEquiv
  have hD : HasFDerivAt φ (D : E →L[ℝ] F) a := (hφ.differentiableAt (by simp)).hasFDerivAt
  let e := hφ.toOpenPartialHomeomorph φ hD (by simp)
  have hae : a ∈ e.source := hφ.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hbe : b ∈ e.target := hφa ▸ e.map_source hae
  have heba : e.symm b = a := by
    rw [← hφa]
    exact e.left_inv hae
  have hse : ContDiffAt ℝ ∞ e.symm b := by
    rw [← hφa]
    exact hφ.to_localInverse hD (by simp)
  let P := c.target ∩ c.symm ⁻¹' (S : Set M)
  have hP : IsOpen P := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target x) S.isOpen
  have hcP : ContinuousOn (f ∘ ⇑c.symm) P :=
    hf.continuousOn.comp
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).continuousOn.mono inter_subset_left) inter_subset_right
  let Q := P ∩ (f ∘ ⇑c.symm) ⁻¹' d.source
  have hdopen : IsOpen d.source := by
    rw [show d.source = _ from extChartAt_source J (f x)]
    exact (chartAt G (f x)).open_source
  have hQ : IsOpen Q := hcP.isOpen_inter_preimage hP hdopen
  have haQ : a ∈ Q := ⟨⟨ha, by change c.symm a ∈ S; rwa [hca]⟩, by
    change f (c.symm a) ∈ d.source
    rw [hca]
    exact mem_extChartAt_source (f x)⟩
  let R := e.target ∩ e.symm ⁻¹' Q
  have hR : IsOpen R := e.symm.continuousOn.isOpen_inter_preimage e.open_target hQ
  have hbR : b ∈ R := ⟨hbe, by change e.symm b ∈ Q; rwa [heba]⟩
  have hdcont : ContinuousOn d d.source := by
    change ContinuousOn (extChartAt J (f x)) (extChartAt J (f x)).source
    rw [extChartAt_source]
    exact (contMDiffOn_extChartAt (I := J) (n := ∞)).continuousOn
  let T : Opens N := ⟨d.source ∩ d ⁻¹' R, hdcont.isOpen_inter_preimage hdopen hR⟩
  let g := ⇑c.symm ∘ ⇑e.symm ∘ ⇑d
  refine ⟨T, g, ⟨mem_extChartAt_source (f x), hbR⟩, ?_, ?_, ?_⟩
  · intro z hz
    exact hz.2.2.1.2
  · intro z hz
    have ht : d z ∈ e.target := hz.2.1
    have hdz : f (g z) ∈ d.source := hz.2.2.2
    have hr : d (f (g z)) = d z := e.right_inv ht
    exact d.injOn hdz hz.1 hr
  · have hc' : ContMDiffAt 𝓘(ℝ, E) I ∞ c.symm (e.symm b) := by rwa [heba]
    exact hc'.comp (f x) (hse.contMDiffAt.comp (f x) hd')

private theorem diffeomorphOfOpenInjective {f : M → N} (S : Opens M)
    (hf : ContMDiffOn I J ∞ f S) (hi : InjOn f S)
    (hd : ∀ x ∈ S, Function.Bijective (mfderiv I J f x)) :
    ∃ (T : Opens N) (e : Diffeomorph I J S T ∞), ∀ x : S, (e x).val = f x.val := by
  have himage : IsOpen (f '' (S : Set M)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨T, g, hT, hg, hright, _⟩ := chartLocalInverse hx hf (hd x hx)
    exact Filter.mem_of_superset (T.isOpen.mem_nhds hT) (fun y hy => ⟨g y, hg hy, hright hy⟩)
  let T : Opens N := ⟨f '' (S : Set M), himage⟩
  let e : S ≃ T := Equiv.ofBijective (fun x : S => ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩)
    ⟨fun x y h => Subtype.ext (hi x.property y.property (congrArg Subtype.val h)),
      fun y => by
        rcases y.property with ⟨x, hx, he⟩
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
  have hforward : ContMDiff I J ∞ e := by
    apply (ContMDiff.subtypeVal_comp_iff T e).mp
    intro x
    exact (contMDiffAt_subtype_iff (x := x)).mpr (hf.contMDiffAt (S.isOpen.mem_nhds x.property))
  have hback : ContMDiff J I ∞ e.symm := by
    apply (ContMDiff.subtypeVal_comp_iff S e.symm).mp
    intro y
    let x := e.symm y
    have he : f x.val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    obtain ⟨Q, g, hQ, hg, hright, hsm⟩ := chartLocalInverse x.property hf (hd x.val x.property)
    rw [he] at hQ hsm
    have hnear : {z : T | z.val ∈ Q} ∈ 𝓝 y :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Q.isOpen.mem_nhds hQ)
    have heq : (g ∘ (Subtype.val : T → N)) =ᶠ[𝓝 y] (Subtype.val ∘ e.symm) := by
      filter_upwards [hnear] with z hz
      exact hi (hg hz) (e.symm z).property ((hright hz).trans
        (congrArg Subtype.val (e.apply_symm_apply z)).symm)
    exact (hsm.comp y contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq heq.symm
  exact ⟨T, ⟨e, hforward, hback⟩, fun _ => rfl⟩

end


section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

private noncomputable def verticalDeriv (I : ModelWithCorners ℝ E H)
    (f : ℝ × M → ℝ) (p : ℝ × M) : ℝ :=
  mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) f p (1, 0)

private theorem verticalDeriv_hasDerivAt {f : ℝ × M → ℝ} {p : ℝ × M}
    (hf : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ) f p) :
    HasDerivAt (fun t : ℝ => f (t, p.2)) (verticalDeriv I f p) p.1 := by
  have hg : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun t : ℝ => (t, p.2)) :=
    contMDiff_id.prodMk contMDiff_const
  have hg' := hg.mdifferentiableAt (x := p.1) (by simp)
  have hd : DifferentiableAt ℝ (fun t : ℝ => f (t, p.2)) p.1 :=
    mdifferentiableAt_iff_differentiableAt.mp (hf.comp p.1 hg')
  have hm := mfderiv_comp p.1 hf hg'
  rw [mfderiv_eq_fderiv, mfderiv_prod_left] at hm
  have he : deriv (fun t : ℝ => f (t, p.2)) p.1 = verticalDeriv I f p :=
    DFunLike.congr_fun hm (1 : ℝ)
  rw [← he]
  exact hd.hasDerivAt

private theorem verticalDeriv_continuousOn {f : ℝ × M → ℝ} {D : Opens (ℝ × M)}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f D) :
    ContinuousOn (verticalDeriv I f) D := by
  intro p hp
  let J := 𝓘(ℝ).prod I
  let c := extChartAt J p
  let b := extChartAt I p.2
  let R := c.target ∩ c.symm ⁻¹' (D : Set (ℝ × M))
  have hbs : (⇑c.symm : ℝ × E → ℝ × M) = Prod.map id b.symm := by
    dsimp only [c, J, b]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hbt : c.target = Set.univ ×ˢ b.target := by
    dsimp only [c, J, b]
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hR : IsOpen R := (contMDiffOn_extChartAt_symm (I := J) (n := ∞) p).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target p) D.isOpen
  have hcp := c.left_inv (mem_extChartAt_source (I := J) p)
  have hmem : c p ∈ R := ⟨mem_extChartAt_target p, by change c.symm (c p) ∈ D; rwa [hcp]⟩
  have hcomp : ContDiffOn ℝ ∞ (f ∘ ⇑c.symm) R := by
    apply (contMDiffOn_iff_contDiffOn).mp
    exact hf.comp ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) p).mono inter_subset_left) inter_subset_right
  let d := fun q : ℝ × E => fderiv ℝ (f ∘ ⇑c.symm) q (1, 0)
  have hd : ContinuousAt d (c p) :=
    ((hcomp.contDiffAt (hR.mem_nhds hmem)).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have hc := (chartSmoothAt (mem_extChartAt_source (I := J) p)).continuousAt
  have heq : d ∘ ⇑c =ᶠ[𝓝 p] verticalDeriv I f := by
    filter_upwards [hc.preimage_mem_nhds (hR.mem_nhds hmem), extChartAt_source_mem_nhds (I := J) p] with x hx hs
    have hb : (c x).2 ∈ b.target := (hbt ▸ hx.1).2
    have hder : mfderiv 𝓘(ℝ, ℝ × E) J c.symm (c x) =
        (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv 𝓘(ℝ, E) I b.symm (c x).2) := by
      rw [hbs]
      have h := mfderiv_prodMap
        (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := (c x).1))
        ((chartSymmSmoothAt hb).mdifferentiableAt (by simp))
      rw [mfderiv_id] at h
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h
    have hv : mfderiv 𝓘(ℝ, ℝ × E) J c.symm (c x) (1, 0) = (1, 0) := by
      rw [hder]
      change (1, mfderiv 𝓘(ℝ, E) I b.symm (c x).2 0) = (1, 0)
      rw [map_zero]
    change fderiv ℝ (f ∘ ⇑c.symm) (c x) (1, 0) = mfderiv J 𝓘(ℝ) f x (1, 0)
    rw [← mfderiv_eq_fderiv, mfderiv_comp (c x)
      ((hf.contMDiffAt (D.isOpen.mem_nhds hx.2)).mdifferentiableAt (by simp))
      ((chartSymmSmoothAt hx.1).mdifferentiableAt (by simp)), c.left_inv hs]
    change mfderiv J 𝓘(ℝ) f x (mfderiv 𝓘(ℝ, ℝ × E) J c.symm (c x) (1, 0)) = _
    rw [hv]
  exact ((hd.comp hc).congr heq).continuousWithinAt

variable (I) in
private def positiveVertical (f : ℝ × M → ℝ)
    (D : Opens (ℝ × M)) (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f D) : Opens (ℝ × M) :=
  ⟨(D : Set (ℝ × M)) ∩ verticalDeriv I f ⁻¹' Ioi 0,
    (verticalDeriv_continuousOn (I := I) hf).isOpen_inter_preimage D.isOpen isOpen_Ioi⟩

private def verticalTube (D : Opens (ℝ × M)) : Opens (ℝ × M) :=
  ⟨{ p | ∀ r ∈ Icc (0 : ℝ) 1, (r * p.1, p.2) ∈ D }, verticalStrip_open D.isOpen⟩

private theorem verticalTube_zero {D : Opens (ℝ × M)} {y : M}
    (hy : (0, y) ∈ D) : (0, y) ∈ verticalTube D := by
  intro r _
  simpa only [mul_zero] using hy

private theorem verticalTube_le (D : Opens (ℝ × M)) : verticalTube D ≤ D := by
  intro p hp
  have h := hp 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [one_mul, Prod.mk.eta] using h

private theorem verticalTube_inj {f : ℝ × M → ℝ} {D : Opens (ℝ × M)}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f D) :
    InjOn (fun p : ℝ × M => (f p, p.2)) (verticalTube (positiveVertical I f D hf)) :=
  verticalStrip_injOn
    (fun p hp => verticalDeriv_hasDerivAt (I := I)
      ((hf.contMDiffAt (D.isOpen.mem_nhds hp.1)).mdifferentiableAt (by simp)))
    (fun _ hp => hp.2)

end


private theorem linear_vertical_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ℝ × E) →L[ℝ] ℝ) (t : ℝ) (v : E) :
    L (t, v) = t * L (1, 0) + L (0, v) := by
  have he : (t, v) = t • ((1, 0) : ℝ × E) + (0, v) := by
    ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul]

private theorem fiber_derivative_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ℝ × E) →L[ℝ] ℝ) (h : L (1, 0) ≠ 0) :
    Function.Bijective (fun p : ℝ × E => (L p, p.2)) := by
  constructor
  · rintro ⟨s, u⟩ ⟨t, v⟩ he
    have hv : u = v := congrArg Prod.snd he
    subst v
    have hl : L (s, u) = L (t, u) := congrArg Prod.fst he
    rw [linear_vertical_split L s u, linear_vertical_split L t u] at hl
    exact Prod.ext (mul_right_cancel₀ h (add_right_cancel hl)) rfl
  · rintro ⟨t, v⟩
    refine ⟨((t - L (0, v)) / L (1, 0), v), Prod.ext ?_ rfl⟩
    change L (_, v) = t
    rw [linear_vertical_split, div_mul_cancel₀ _ h, sub_add_cancel]

private theorem slice_derivative_bijective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (ℝ × E) →L[ℝ] (ℝ × F)) (R : (ℝ × F) →L[ℝ] (ℝ × E))
    (hRL : Function.LeftInverse R L) (hLR : Function.RightInverse R L)
    (hr : (R (1, 0)).1 ≠ 0) :
    Function.Bijective (fun v : E => (L (0, v)).2) := by
  let P := (ContinuousLinearMap.fst ℝ ℝ E).comp R
  have hP : P (1, 0) ≠ 0 := hr
  let B := (ContinuousLinearMap.snd ℝ ℝ F).comp (L.comp (ContinuousLinearMap.inr ℝ ℝ E))
  change Function.Bijective B
  constructor
  · intro u v huv
    have hzero : B (u - v) = 0 := by rw [map_sub, huv, sub_self]
    let s := (L (0, u - v)).1
    have hs : L (0, u - v) = (s, 0) := Prod.ext rfl hzero
    have hfst : P (s, 0) = 0 := by
      change (R (s, 0)).1 = 0
      rw [← hs, hRL]
    rw [linear_vertical_split, show P ((0, 0) : ℝ × F) = 0 from P.map_zero, add_zero] at hfst
    have hs0 := (mul_eq_zero.mp hfst).resolve_right hP
    have hs' : L (0, u - v) = 0 := by rw [hs, hs0]; rfl
    exact sub_eq_zero.mp (by
      have he := hRL (0, u - v)
      rw [hs', map_zero] at he
      exact (congrArg Prod.snd he).symm)
  · intro v
    let t := -P (0, v) / P (1, 0)
    have ht : (R (t, v)).1 = 0 := by
      change P (t, v) = 0
      rw [linear_vertical_split, div_mul_cancel₀ _ hP, neg_add_cancel]
    let w := (R (t, v)).2
    have hw : (0, w) = R (t, v) := Prod.ext ht.symm rfl
    refine ⟨w, ?_⟩
    change (L (0, w)).2 = v
    rw [hw, hLR]

section

variable {n : ℕ} {K Y : Type*} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  [TopologicalSpace Y] [ChartedSpace (Eucl (2 * n + 1)) Y]
  [IsManifold (model n) ∞ K] [IsManifold (model (2 * n + 1)) ∞ Y]
  {lambdaY : OneForm (model (2 * n + 1)) Y} {i : K → Y}
  {A : Opens (ℝ × Jet n K)} {V : Opens (ℝ × Y)}

private noncomputable def backAmbient (W : WeinsteinChart lambdaY i A V) (j₀ : Jet n K) :
    ℝ × Y → ℝ × Jet n K :=
  extendOpen V (fun p => (W.map.symm p).val) (0, j₀)

private theorem backAmbient_smooth (W : WeinsteinChart lambdaY i A V) (j₀ : Jet n K) :
    ContMDiffOn (𝓘(ℝ).prod (model (2 * n + 1))) (𝓘(ℝ).prod (jetModel n)) ∞ (backAmbient W j₀) V :=
  extendOpen_smooth V (contMDiff_subtype_val.comp W.map.symm.contMDiff) _

private theorem chartAmbient_mem (W : WeinsteinChart lambdaY i A V) (y₀ : Y)
    {z : ℝ × Jet n K} (hz : z ∈ A) : chartAmbient W y₀ z ∈ V := by
  rw [chartAmbient_eq W y₀ ⟨z, hz⟩]
  exact (W.map ⟨z, hz⟩).property

private theorem backAmbient_left (W : WeinsteinChart lambdaY i A V) (y₀ : Y) (j₀ : Jet n K)
    {z : ℝ × Jet n K} (hz : z ∈ A) : backAmbient W j₀ (chartAmbient W y₀ z) = z := by
  rw [chartAmbient_eq W y₀ ⟨z, hz⟩]
  unfold backAmbient
  rw [extendOpen_eq, W.map.symm_apply_apply]

private theorem backAmbient_right (W : WeinsteinChart lambdaY i A V) (y₀ : Y) (j₀ : Jet n K)
    {p : ℝ × Y} (hp : p ∈ V) : chartAmbient W y₀ (backAmbient W j₀ p) = p := by
  unfold backAmbient
  rw [extendOpen_eq V _ _ ⟨p, hp⟩, chartAmbient_eq, W.map.apply_symm_apply]

private theorem backAmbient_zero (W : WeinsteinChart lambdaY i A V) (y₀ : Y) (j₀ : Jet n K)
    (t : ℝ) (x : K) : backAmbient W j₀ (t, i x) = (t, zeroJet x) := by
  rw [← chartAmbient_zero W y₀ t x]
  exact backAmbient_left W y₀ j₀ (W.memSource t x)

private theorem sliceBase_bijective (W : WeinsteinChart lambdaY i A V) (y₀ : Y) (j₀ : Jet n K)
    (j : Jet n K) (hj : j ∈ zeroTimeSlice A)
    (hr : verticalDeriv (model (2 * n + 1)) (Prod.fst ∘ backAmbient W j₀) (sliceAmbient W y₀ j) ≠ 0) :
    Function.Bijective (mfderiv (jetModel n) (model (2 * n + 1)) (Prod.snd ∘ sliceAmbient W y₀) j) := by
  let I := 𝓘(ℝ).prod (jetModel n)
  let J := 𝓘(ℝ).prod (model (2 * n + 1))
  let W₁ := chartAmbient W y₀
  let W₂ := backAmbient W j₀
  let z : ℝ × Jet n K := (0, j)
  let p := W₁ z
  have hz : z ∈ A := hj
  have hp : p ∈ V := chartAmbient_mem W y₀ hz
  have hW₂ : W₂ p = z := backAmbient_left W y₀ j₀ hz
  have h₁ := ((chartAmbient_smooth W y₀).contMDiffAt (A.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have h₂ := ((backAmbient_smooth W j₀).contMDiffAt (V.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  change MDifferentiableAt I J W₁ z at h₁
  change MDifferentiableAt J I W₂ p at h₂
  let L := mfderiv I J W₁ z
  let R := mfderiv J I W₂ p
  have hRL : Function.LeftInverse R L := by
    have he : W₂ ∘ W₁ =ᶠ[𝓝 z] id :=
      Filter.mem_of_superset (A.isOpen.mem_nhds hz) (fun _ h => backAmbient_left W y₀ j₀ h)
    have hd := mfderiv_comp z h₂ h₁
    rw [he.mfderiv_eq, mfderiv_id] at hd
    exact fun v => (DFunLike.congr_fun hd v).symm
  have hLR : Function.RightInverse R L := by
    have he : W₁ ∘ W₂ =ᶠ[𝓝 p] id :=
      Filter.mem_of_superset (V.isOpen.mem_nhds hp) (fun _ h => backAmbient_right W y₀ j₀ h)
    have h₁' : MDifferentiableAt I J W₁ (W₂ p) := by rwa [hW₂]
    have hd := mfderiv_comp p h₁' h₂
    rw [he.mfderiv_eq, mfderiv_id, hW₂] at hd
    exact fun v => (DFunLike.congr_fun hd v).symm
  have hR : (R (1, 0)).1 ≠ 0 := by
    unfold verticalDeriv at hr
    change mfderiv J 𝓘(ℝ) (Prod.fst ∘ W₂) p (1, 0) ≠ 0 at hr
    rw [mfderiv_comp p mdifferentiableAt_fst h₂, mfderiv_fst] at hr
    exact hr
  have hs := ((sliceAmbient_smooth W y₀).contMDiffAt
    ((zeroTimeSlice A).isOpen.mem_nhds hj)).mdifferentiableAt (by simp)
  rw [mfderiv_comp j mdifferentiableAt_snd hs, mfderiv_snd]
  have heq : (fun v : JetE n => (L (0, v)).2) =
      ⇑((ContinuousLinearMap.snd ℝ ℝ (Eucl (2 * n + 1))).comp
        (mfderiv (jetModel n) J (sliceAmbient W y₀) j)) := by
    funext v
    exact congrArg Prod.snd (sliceAmbient_derivative W y₀ j hj v).symm
  exact heq ▸ slice_derivative_bijective L R hRL hLR hR

end


section

variable {n : ℕ} {K : Type*} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  [IsManifold (model n) ∞ K]

private def correctJet (f : Jet n K → ℝ) (j : Jet n K) : Jet n K := (j.1 + f j, j.2)

private theorem correctJet_smooth {S : Set (Jet n K)} {f : Jet n K → ℝ}
    (hf : ContMDiffOn (jetModel n) 𝓘(ℝ) ∞ f S) :
    ContMDiffOn (jetModel n) (jetModel n) ∞ (correctJet f) S :=
  (contMDiff_fst.contMDiffOn.add hf).prodMk contMDiff_snd.contMDiffOn

private theorem correctJet_form {f : Jet n K → ℝ} (j : Jet n K)
    (hf : MDifferentiableAt (jetModel n) 𝓘(ℝ) f j) (v : JetE n) :
    let df : JetE n →L[ℝ] ℝ := mfderiv (jetModel n) 𝓘(ℝ) f j
    jetForm (correctJet f j) (mfderiv (jetModel n) (jetModel n) (correctJet f) j v) =
      jetForm j v + df v := by
  dsimp only
  let C := correctJet f
  have hfst' : MDifferentiableAt (jetModel n) 𝓘(ℝ) (fun k : Jet n K => k.1) j :=
    mdifferentiableAt_fst
  have hc : MDifferentiableAt (jetModel n) (jetModel n) C j :=
    (hfst'.add hf).prodMk mdifferentiableAt_snd
  have hbase : jetBase ∘ C = (@jetBase n K _ _) := rfl
  have h₁ := mfderiv_comp j (jetBase_smooth.mdifferentiableAt (x := C j) (by simp)) hc
  have h₁' : mfderiv (jetModel n) (model n) jetBase (C j)
      (mfderiv (jetModel n) (jetModel n) C j v) = mfderiv (jetModel n) (model n) jetBase j v := by
    rw [hbase] at h₁
    exact (DFunLike.congr_fun h₁ v).symm
  have hfst : Prod.fst ∘ C = (fun k : Jet n K => k.1) + f := rfl
  have h₂ := mfderiv_comp j (mdifferentiableAt_fst (x := C j)) hc
  rw [hfst, mfderiv_add hfst' hf] at h₂
  have h₂' : mfderiv (jetModel n) 𝓘(ℝ) Prod.fst (C j)
      (mfderiv (jetModel n) (jetModel n) C j v) =
      (show ℝ from mfderiv (jetModel n) 𝓘(ℝ) Prod.fst j v) +
        (show ℝ from mfderiv (jetModel n) 𝓘(ℝ) f j v) :=
    (DFunLike.congr_fun h₂ v).symm
  change (show ℝ from mfderiv (jetModel n) 𝓘(ℝ) Prod.fst (C j)
      (mfderiv (jetModel n) (jetModel n) C j v)) -
      (show ℝ from j.2.2 (mfderiv (jetModel n) (model n) jetBase (C j)
        (mfderiv (jetModel n) (jetModel n) C j v))) =
    (show ℝ from mfderiv (jetModel n) 𝓘(ℝ) Prod.fst j v) -
      (show ℝ from j.2.2 (mfderiv (jetModel n) (model n) jetBase j v)) +
      (show ℝ from mfderiv (jetModel n) 𝓘(ℝ) f j v)
  rw [h₁', h₂']
  let dz : ℝ := mfderiv (jetModel n) 𝓘(ℝ) Prod.fst j v
  let df : ℝ := mfderiv (jetModel n) 𝓘(ℝ) f j v
  let pdq : ℝ := j.2.2 (mfderiv (jetModel n) (model n) jetBase j v)
  change dz + df - pdq = dz - pdq + df
  abel

private theorem correctJet_zero {f : Jet n K → ℝ} (x : K) (hf : f (zeroJet x) = 0) :
    correctJet f (zeroJet x) = zeroJet x := by
  unfold correctJet
  rw [hf, add_zero]

end



private theorem derivative_open_restriction
    {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]
    {U : Opens M} {f : M → N} (hf : ContMDiffOn I J ∞ f U) (x : U) :
    mfderiv I J (fun z : U => f z.val) x = mfderiv I J f x.val := by
  have h := mfderiv_comp x
    ((hf.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp))
  rw [opens_val_derivative] at h
  exact h.trans (ContinuousLinearMap.comp_id _)

section

variable {n : ℕ} {K Y : Type*} [TopologicalSpace K] [ChartedSpace (Eucl n) K]
  [TopologicalSpace Y] [ChartedSpace (Eucl (2 * n + 1)) Y]
  [IsManifold (model n) ∞ K] [IsManifold (model (2 * n + 1)) ∞ Y]
  {lambdaY : OneForm (model (2 * n + 1)) Y}

private theorem shiftCylinder_preserves
    (hContact : IsContactForm (model (2 * n + 1)) lambdaY)
    {U : Opens (Jet n K)} {V : Opens Y}
    (ψ : Diffeomorph (jetModel n) (model (2 * n + 1)) U V ∞) {g : U → ℝ}
    (hg : ContMDiff (jetModel n) 𝓘(ℝ) ∞ g)
    (hContactPull : ∀ (j : U) w, lambdaY (ψ j).val
      (mfderiv (jetModel n) (model (2 * n + 1)) (fun k : U => (ψ k).val) j w) =
        Real.exp (-g j) * jetForm j.val w)
    (p : cylinder U) (v w : ℝ × JetE n) :
    let e := shiftCylinder ψ hg
    let D := mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (model (2 * n + 1)))
      (fun q : cylinder U => (e q).val) p
    let Dinc := mfderiv (𝓘(ℝ).prod (jetModel n)) (𝓘(ℝ).prod (jetModel n))
      (fun q : cylinder U => q.val) p
    symplectizationForm (model (2 * n + 1)) lambdaY (e p).val (D v) (D w) =
      symplectizationForm (jetModel n) jetForm p.val (Dinc v) (Dinc w) := by
  let I := 𝓘(ℝ).prod (jetModel n)
  let J := 𝓘(ℝ).prod (model (2 * n + 1))
  let e := shiftCylinder ψ hg
  let A : cylinder U → ℝ × Jet n K := Subtype.val
  let B : cylinder U → ℝ × Y := fun q => (e q).val
  let proj := cylinderProjection U
  let η : U → Y := fun j => (ψ j).val
  let α : OneForm I (ℝ × Jet n K) := symplectizationPrimitive (jetModel n) jetForm
  let β := symplectizationPrimitive (model (2 * n + 1)) lambdaY
  have hA : ContMDiff I I ∞ A := contMDiff_subtype_val
  have hB : ContMDiff I J ∞ B := contMDiff_subtype_val.comp e.contMDiff
  have hproj := cylinderProjection_smooth (I := jetModel n) U
  have hη : ContMDiff (jetModel n) (model (2 * n + 1)) ∞ η :=
    contMDiff_subtype_val.comp ψ.contMDiff
  have hform : pullForm I J B β = pullForm I I A α := by
    funext q
    apply ContinuousLinearMap.ext
    intro u
    let j := proj q
    let u' := mfderiv I (jetModel n) proj q u
    have hBr : (mfderiv I J B q u).2 = mfderiv (jetModel n) (model (2 * n + 1)) η j u' := by
      have he : (Prod.snd ∘ B) = η ∘ proj := rfl
      have h₁ := mfderiv_comp q mdifferentiableAt_snd (hB.mdifferentiableAt (by simp))
      have h₂ := mfderiv_comp q (hη.mdifferentiableAt (by simp)) (hproj.mdifferentiableAt (by simp))
      rw [he, h₂, mfderiv_snd] at h₁
      exact (DFunLike.congr_fun h₁ u).symm
    have hAr : (mfderiv I I A q u).2 = u' := by
      have he : Prod.snd ∘ A = (Subtype.val : U → Jet n K) ∘ proj := rfl
      have h₁ := mfderiv_comp q mdifferentiableAt_snd (hA.mdifferentiableAt (by simp))
      have h₂ := mfderiv_comp q
        ((contMDiff_subtype_val (I := jetModel n) (U := U) (n := ∞)).mdifferentiableAt (by simp))
        (hproj.mdifferentiableAt (by simp))
      rw [he, h₂, opens_val_derivative, mfderiv_snd] at h₁
      exact (DFunLike.congr_fun h₁ u).symm
    change Real.exp (q.val.1 + g j) *
        lambdaY (η j) (mfderiv I J B q u).2 =
      Real.exp q.val.1 * jetForm j.val (mfderiv I I A q u).2
    rw [hBr, hAr, hContactPull j u', Real.exp_add, mul_assoc, ← mul_assoc (Real.exp (g j)),
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hY := smoothCoordinateForm hContact.1
  have hK (j : Jet n K) := coordinateForm_jet_smooth j
  have hY₁ := ((hY (B p).2).contDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _))).differentiableAt (by simp)
  have hK₁ := ((hK (A p).2).contDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _))).differentiableAt (by simp)
  have hY₂ := (((coordinateForm_symplectization_smooth hY (B p))).contDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _))).differentiableAt (by simp)
  have hK₂ := (((coordinateForm_symplectization_smooth hK (A p))).contDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _))).differentiableAt (by simp)
  have h₁ := exteriorDerivative_pullback_on (α := β) isOpen_univ hB.contMDiffOn
    p (Set.mem_univ p) hY₂ v w
  have h₂ := exteriorDerivative_pullback_on (α := α) isOpen_univ hA.contMDiffOn
    p (Set.mem_univ p) hK₂ v w
  rw [hform, h₂] at h₁
  have hKext := exteriorDerivative_symplectization (A p) hK₁
    (mfderiv I I A p v) (mfderiv I I A p w)
  have hYext := exteriorDerivative_symplectization (B p) hY₁
    (mfderiv I J B p v) (mfderiv I J B p w)
  exact hYext.symm.trans (h₁.symm.trans hKext)

end


set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_141729.main := by
  classical
  intro n K _ _ Y _ _ _ _ _ _ _ _ lambdaY hContact i _ _ hWeinstein
  rcases isEmpty_or_nonempty K with hK | hK
  · let U : Opens (Jet n K) := ⊥
    let V : Opens Y := ⊥
    let e : U ≃ V :=
      ⟨fun x => False.elim x.property, fun y => False.elim y.property,
        fun x => False.elim x.property, fun y => False.elim y.property⟩
    let ψ : Diffeomorph (jetModel n) (model (2 * n + 1)) U V ∞ :=
      ⟨e, fun x => False.elim x.property, fun y => False.elim y.property⟩
    let g : U → ℝ := fun _ => 0
    have hg : ContMDiff (jetModel n) 𝓘(ℝ) ∞ g := contMDiff_const
    let F : WeinsteinChart lambdaY i (cylinder U) (cylinder V) :=
      ⟨shiftCylinder ψ hg, fun _ x => isEmptyElim x, fun _ x => isEmptyElim x,
        fun p => False.elim p.property⟩
    exact ⟨U, V, ψ, g, F, hg, fun x => isEmptyElim x, fun _ j => False.elim j.property,
      fun j => False.elim j.property⟩
  let x₀ := Classical.choice hK
  obtain ⟨A, V₀, hW⟩ := hWeinstein
  let W := Classical.choice hW
  let y₀ := i x₀
  let j₀ := zeroJet (n := n) x₀
  obtain ⟨S, f, hfzero, hSA, hf, hdf⟩ := chartDifference_primitive W y₀ hContact
  let q := sliceAmbient W y₀
  let b := Prod.snd ∘ q
  let τ := Prod.fst ∘ backAmbient W j₀
  let c := (fun j : Jet n K => j.1) + f
  have hτ : ContMDiffOn (𝓘(ℝ).prod (model (2 * n + 1))) 𝓘(ℝ) ∞ τ V₀ :=
    contMDiff_fst.comp_contMDiffOn (backAmbient_smooth W j₀)
  have hc : ContMDiffOn (jetModel n) 𝓘(ℝ) ∞ c S :=
    contMDiff_fst.contMDiffOn.add hf
  let T := verticalTube (positiveVertical (model (2 * n + 1)) τ V₀ hτ)
  let I₀ := (model n).prod 𝓘(ℝ, Eucl n →L[ℝ] ℝ)
  let S₁ := verticalTube (positiveVertical I₀ c S hc)
  have hS₁ : S₁ ≤ S := fun _ hj => (verticalTube_le _ hj).1
  have hq : ContMDiffOn (jetModel n) (𝓘(ℝ).prod (model (2 * n + 1))) ∞ q S₁ :=
    (sliceAmbient_smooth W y₀).mono (hS₁.trans hSA)
  let D : Opens (Jet n K) := ⟨(S₁ : Set (Jet n K)) ∩ q ⁻¹' T,
    hq.continuousOn.isOpen_inter_preimage S₁.isOpen T.isOpen⟩
  have hDS : D ≤ S := fun _ hj => hS₁ hj.1
  have hqzero (x : K) : q (zeroJet x) = (0, i x) := chartAmbient_zero W y₀ 0 x
  have hDzero (x : K) : zeroJet x ∈ D := by
    have hx := (hfzero x).1
    constructor
    · apply verticalTube_zero
      refine ⟨hx, ?_⟩
      have he : verticalDeriv I₀ f (zeroJet x) = 0 := by
        unfold verticalDeriv
        rw [(hdf _ hx).mfderiv, chartDifference_zero W y₀ x]
        rfl
      have hfz : HasDerivAt (fun t : ℝ => f (t, (zeroJet (n := n) x).2)) 0 0 := by
        have hd := verticalDeriv_hasDerivAt (I := I₀) (hdf _ hx).mdifferentiableAt
        rw [he] at hd
        exact hd
      have hc1 : HasDerivAt (fun t : ℝ => c (t, (zeroJet (n := n) x).2)) 1 0 := by
        have hs := (hasDerivAt_id (0 : ℝ)).add hfz
        have hfun : (id + fun t : ℝ => f (t, (zeroJet (n := n) x).2)) =
            (fun t : ℝ => c (t, (zeroJet (n := n) x).2)) := by
          funext t
          rfl
        rw [hfun, add_zero] at hs
        exact hs
      have hd := verticalDeriv_hasDerivAt (I := I₀)
        ((hc.contMDiffAt (S.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))
      change 0 < verticalDeriv I₀ c (zeroJet x)
      rw [hd.unique hc1]
      exact zero_lt_one
    · change q (zeroJet x) ∈ T
      rw [hqzero]
      apply verticalTube_zero
      have hp : (0, i x) ∈ V₀ :=
        hqzero x ▸ chartAmbient_mem W y₀ (W.memSource 0 x)
      refine ⟨hp, ?_⟩
      have hd := verticalDeriv_hasDerivAt (I := model (2 * n + 1))
        ((hτ.contMDiffAt (V₀.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
      have ht : (fun t : ℝ => τ (t, i x)) = id := by
        funext t
        exact congrArg Prod.fst (backAmbient_zero W y₀ j₀ t x)
      change HasDerivAt (fun t : ℝ => τ (t, i x)) (verticalDeriv (model (2 * n + 1)) τ (0, i x)) 0 at hd
      rw [ht] at hd
      change 0 < verticalDeriv (model (2 * n + 1)) τ (0, i x)
      rw [hd.unique (hasDerivAt_id 0)]
      exact zero_lt_one
  have hb : ContMDiffOn (jetModel n) (model (2 * n + 1)) ∞ b D :=
    contMDiff_snd.comp_contMDiffOn (hq.mono (fun _ hj => hj.1))
  have hC₀ : ContMDiffOn (jetModel n) (jetModel n) ∞ (correctJet f) D :=
    correctJet_smooth (hf.mono hDS)
  have hCinj : InjOn (correctJet f) D := by
    intro j hj k hk he
    exact (verticalTube_inj hc) hj.1 hk.1 he
  have hCbij (j : Jet n K) (hj : j ∈ D) :
      Function.Bijective (mfderiv (jetModel n) (jetModel n) (correctJet f) j) := by
    have h := (verticalTube_le _ hj.1).2
    have hc' := (hc.contMDiffAt (S.isOpen.mem_nhds (hDS hj))).mdifferentiableAt (by simp)
    change Function.Bijective (mfderiv (jetModel n) (jetModel n) (fun p => (c p, p.2)) j)
    rw [mfderiv_prodMk hc' mdifferentiableAt_snd, mfderiv_snd]
    exact fiber_derivative_bijective _ (ne_of_gt h)
  have hbinj : InjOn b D := by
    intro j hj k hk he
    have hj' : (0, j) ∈ A := hSA (hDS hj)
    have hk' : (0, k) ∈ A := hSA (hDS hk)
    have hjb : backAmbient W j₀ (q j) = (0, j) := backAmbient_left W y₀ j₀ hj'
    have hkb : backAmbient W j₀ (q k) = (0, k) := backAmbient_left W y₀ j₀ hk'
    have hv : τ (q j) = τ (q k) :=
      (congrArg Prod.fst hjb).trans (congrArg Prod.fst hkb).symm
    have heq : q j = q k := (verticalTube_inj hτ) hj.2 hk.2 (Prod.ext hv he)
    exact congrArg Prod.snd (hjb.symm.trans ((congrArg (backAmbient W j₀) heq).trans hkb))
  have hbbij (j : Jet n K) (hj : j ∈ D) :
      Function.Bijective (mfderiv (jetModel n) (model (2 * n + 1)) b j) :=
    sliceBase_bijective W y₀ j₀ j (hSA (hDS hj)) (ne_of_gt (verticalTube_le _ hj.2).2)
  obtain ⟨U, C, hC⟩ := diffeomorphOfOpenInjective D hC₀ hCinj hCbij
  obtain ⟨V, B, hB⟩ := diffeomorphOfOpenInjective D hb hbinj hbbij
  let ψ := C.symm.trans B
  let g : U → ℝ := fun j => (q (C.symm j).val).1
  have hqD : ContMDiff (jetModel n) (𝓘(ℝ).prod (model (2 * n + 1))) ∞ (fun k : D => q k.val) := by
    intro k
    exact (contMDiffAt_subtype_iff (x := k)).mpr
      (hq.contMDiffAt (S₁.isOpen.mem_nhds k.property.1))
  have hg : ContMDiff (jetModel n) 𝓘(ℝ) ∞ g :=
    contMDiff_fst.comp (hqD.comp C.symm.contMDiff)
  have hzero (x : K) : ∃ hx : zeroJet x ∈ U,
      (ψ ⟨zeroJet x, hx⟩).val = i x ∧ g ⟨zeroJet x, hx⟩ = 0 := by
    let k : D := ⟨zeroJet x, hDzero x⟩
    have hck : (C k).val = zeroJet x :=
      (hC k).trans (correctJet_zero x (hfzero x).2)
    have hx : zeroJet x ∈ U := hck ▸ (C k).property
    have he : (⟨zeroJet x, hx⟩ : U) = C k := Subtype.ext hck.symm
    refine ⟨hx, ?_, ?_⟩
    · change (B (C.symm ⟨zeroJet x, hx⟩)).val = i x
      rw [he, C.symm_apply_apply, hB]
      exact congrArg Prod.snd (hqzero x)
    · change (q (C.symm ⟨zeroJet x, hx⟩).val).1 = 0
      rw [he, C.symm_apply_apply]
      exact congrArg Prod.fst (hqzero x)
  have hContactPull (j : U) (v : JetE n) :
      lambdaY (ψ j).val
        (mfderiv (jetModel n) (model (2 * n + 1)) (fun k : U => (ψ k).val) j v) =
      Real.exp (-g j) * jetForm j.val v := by
    let I := jetModel n
    let J := model (2 * n + 1)
    let k := C.symm j
    let w := mfderiv I I C.symm j v
    let d := mfderiv I J (fun k : U => (ψ k).val) j v
    have hCs := C.symm.contMDiff.mdifferentiableAt (x := j) (by simp)
    have hck : correctJet f k.val = j.val :=
      (hC k).symm.trans (congrArg Subtype.val (C.apply_symm_apply j))
    have hbk : b k.val = (ψ j).val := (hB k).symm
    have hCd : mfderiv I I (correctJet f) k.val w = v := by
      have he : (fun a : D => correctJet f a.val) ∘ ⇑C.symm = (Subtype.val : U → Jet n K) :=
        funext (fun a => (hC (C.symm a)).symm.trans (congrArg Subtype.val (C.apply_symm_apply a)))
      have hs : ContMDiff I I ∞ (fun a : D => correctJet f a.val) := by
        rw [show (fun a : D => correctJet f a.val) = (fun a : D => (C a).val) from funext (fun a => (hC a).symm)]
        exact contMDiff_subtype_val.comp C.contMDiff
      have hd := mfderiv_comp j (hs.mdifferentiableAt (by simp)) hCs
      rw [he, opens_val_derivative, derivative_open_restriction hC₀ k] at hd
      exact (DFunLike.congr_fun hd v).symm
    have hBd : mfderiv I J b k.val w = d := by
      have he : (fun a : D => b a.val) ∘ ⇑C.symm = (fun a : U => (ψ a).val) :=
        funext (fun a => (hB (C.symm a)).symm)
      have hs : ContMDiff I J ∞ (fun a : D => b a.val) := by
        rw [show (fun a : D => b a.val) = (fun a : D => (B a).val) from funext (fun a => (hB a).symm)]
        exact contMDiff_subtype_val.comp B.contMDiff
      have hd := mfderiv_comp j (hs.mdifferentiableAt (by simp)) hCs
      rw [he, derivative_open_restriction hb k] at hd
      exact (DFunLike.congr_fun hd v).symm
    have hqk := ((hq.contMDiffAt (S₁.isOpen.mem_nhds k.property.1))).mdifferentiableAt (by simp)
    have hqb : (mfderiv I (𝓘(ℝ).prod J) q k.val w).2 = d := by
      have he := mfderiv_comp k.val mdifferentiableAt_snd hqk
      rw [mfderiv_snd] at he
      exact (DFunLike.congr_fun he w).symm.trans hBd
    have hfd := hdf k.val (hDS k.property)
    have h := correctJet_form k.val hfd.mdifferentiableAt w
    dsimp only at h
    rw [hCd, hck, hfd.mfderiv] at h
    change jetForm j.val v = jetForm k.val w +
      (Real.exp (q k.val).1 * lambdaY (q k.val).2 (mfderiv I (𝓘(ℝ).prod J) q k.val w).2 -
        jetForm k.val w) at h
    rw [hqb, show (q k.val).2 = (ψ j).val from hbk, ← show g j = (q k.val).1 from rfl] at h
    have he : jetForm j.val v = Real.exp (g j) * lambdaY (ψ j).val d := by linarith
    change lambdaY (ψ j).val d = Real.exp (-g j) * jetForm j.val v
    rw [he, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  let F : WeinsteinChart lambdaY i (cylinder U) (cylinder V) := {
    map := shiftCylinder ψ hg
    memSource := fun _ x => (hzero x).choose
    onZeroSection := by
      intro t x
      let hx := (hzero x).choose
      have hs := (hzero x).choose_spec
      change (t + g ⟨zeroJet x, hx⟩, (ψ ⟨zeroJet x, hx⟩).val) = (t, i x)
      rw [hs.1, hs.2, add_zero]
    preservesForm := shiftCylinder_preserves hContact ψ hg hContactPull }
  refine ⟨U, V, ψ, g, F, hg, fun x => ⟨(hzero x).choose, (hzero x).choose_spec.1⟩,
    fun _ _ => rfl, ?_⟩
  intro j v
  dsimp only
  rw [opens_val_derivative]
  exact hContactPull j v

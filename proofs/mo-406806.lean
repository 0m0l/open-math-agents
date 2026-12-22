import OMAStatements.S_mo_406806

open MeasureTheory Set Function Filter AddCircle Bundle Manifold
open OMA.S_mo_406806
open scoped OMA.S_mo_406806
open scoped InnerProductSpace Topology ENNReal ContDiff Bundle Manifold

namespace FourierCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (U : Angle → E →ₗᵢ[ℂ] E)

def Modes (k : ℤ) : Submodule ℂ E where
  carrier := {u | ∀ t, U t u = fourier k t • u}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv t
    rw [map_add, hu t, hv t, smul_add]
  smul_mem' := by
    intro c u hu t
    rw [map_smul, hu t, smul_comm]

theorem modes_closed (k : ℤ) : IsClosed (Modes U k : Set E) := by
  have h : (Modes U k : Set E) = ⋂ t : Angle, {u : E | U t u = fourier k t • u} := by
    ext u
    simp [Modes]
  rw [h]
  exact isClosed_iInter fun t ↦ isClosed_eq (U t).continuous
    (continuous_const.smul continuous_id)

theorem character_add (k : ℤ) (s t : Angle) :
    fourier k (s + t) = fourier k s * fourier k t := by
  simp [fourier_apply, AddCircle.toCircle_add]

theorem character_derivative (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fourier k (s : Angle))
      ((Complex.I * (k : ℂ)) * fourier k (t : Angle)) t := by
  convert hasDerivAt_fourier period k t using 1
  simp only [period, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem modes_orthogonal :
    OrthogonalFamily ℂ (fun k : ℤ ↦ Modes U k) (fun k ↦ (Modes U k).subtypeₗᵢ) := by
  intro j k hjk u v
  change inner ℂ (u : E) (v : E) = 0
  by_contra hn
  have hu := u.property
  have hv := v.property
  change ∀ t : Angle, U t (u : E) = fourier j t • (u : E) at hu
  change ∀ t : Angle, U t (v : E) = fourier k t • (v : E) at hv
  have he (t : Angle) : fourier (k - j) t = 1 := by
    have hi := (U t).inner_map_map (u : E) (v : E)
    rw [hu, hv, inner_smul_left, inner_smul_right, ← fourier_neg, ← mul_assoc,
      ← fourier_add] at hi
    replace hi : fourier (k - j) t * inner ℂ (u : E) (v : E) =
        1 * inner ℂ (u : E) (v : E) := by simpa [sub_eq_add_neg, add_comm] using hi
    exact mul_right_cancel₀ hn hi
  have hfun : (fun s : ℝ ↦ fourier (k - j) (s : Angle)) = fun _ ↦ (1 : ℂ) :=
    funext fun s ↦ he s
  have hd := character_derivative (k - j) 0
  rw [hfun] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  rw [he, mul_one, mul_eq_zero] at hz
  exact hjk (sub_eq_zero.mp (by exact_mod_cast hz.resolve_left Complex.I_ne_zero)).symm

theorem coeff_in_mode [CompleteSpace E]
    (hadd : ∀ s t u, U (s + t) u = U s (U t u))
    (k : ℤ) (u : E) :
    fourierCoeff (fun t ↦ U t u) k ∈ Modes U k := by
  change ∀ s : Angle, U s (fourierCoeff (fun t ↦ U t u) k) =
    fourier k s • fourierCoeff (fun t ↦ U t u) k
  intro s
  rw [fourierCoeff, ← (U s).integral_comp_comm]
  simp only [map_smul, ← hadd]
  have hshift : (fun t : Angle ↦ fourier (-k) t • U (s + t) u) =
      fun t ↦ fourier k s • (fourier (-k) (s + t) • U (s + t) u) := by
    funext t
    rw [character_add, smul_smul, ← mul_assoc, ← fourier_add, add_neg_cancel, fourier_zero,
      one_mul]
  rw [hshift, integral_smul]
  congr 1
  exact integral_add_left_eq_self (μ := haarAddCircle)
    (fun t : Angle ↦ fourier (-k) t • U t u) s

theorem modes_total [CompleteSpace E]
    (hzero : ∀ u, U 0 u = u) (hadd : ∀ s t u, U (s + t) u = U s (U t u))
    (hc : ∀ u, Continuous (fun t ↦ U t u)) :
    ⊤ ≤ (⨆ k, Modes U k).topologicalClosure := by
  let K : Submodule ℂ E := ⨆ k, Modes U k
  have H : Kᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro u hu
    let f : C(Angle, ℂ) := ⟨fun t ↦ inner ℂ u (U t u),
      continuous_const.inner (hc u)⟩
    have hz (k : ℤ) : fourierCoeff f k = 0 := by
      have hcu := coeff_in_mode U hadd k u
      have hi : inner ℂ u (fourierCoeff (fun t ↦ U t u) k) = 0 :=
        Submodule.inner_left_of_mem_orthogonal
          (show fourierCoeff (fun t ↦ U t u) k ∈ K from le_iSup (Modes U) k hcu) hu
      have hInt : Integrable (fun t : Angle ↦ fourier (-k) t • U t u) haarAddCircle :=
        ((fourier (-k)).continuous.smul (hc u)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      unfold fourierCoeff at hi ⊢
      change (innerSL ℂ u) (∫ t : Angle, fourier (-k) t • U t u ∂haarAddCircle) = 0 at hi
      rw [← (innerSL ℂ u).integral_comp_comm hInt] at hi
      simpa [f, inner_smul_right] using hi
    let F : Lp ℂ 2 (@haarAddCircle period _) := ContinuousMap.toLp (p := 2) haarAddCircle ℂ f
    have hF (k : ℤ) : fourierCoeff F k = 0 := by
      rw [fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle f), hz]
    have h0 : F = 0 := by
      have hsum := hasSum_fourier_series_L2 F
      simp only [hF, zero_smul] at hsum
      exact hsum.unique hasSum_zero
    have hf : f = 0 := (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) haarAddCircle)
      (by simpa [F] using h0)
    have hval := DFunLike.congr_fun hf (0 : Angle)
    change inner ℂ u (U 0 u) = 0 at hval
    rw [hzero, inner_self_eq_zero] at hval
    simpa using hval
  change ⊤ ≤ K.topologicalClosure
  let : CompleteSpace K.topologicalClosure := K.isClosed_topologicalClosure.completeSpace_coe
  have hc' : K.topologicalClosureᗮ = ⊥ :=
    le_antisymm ((Submodule.orthogonal_le K.le_topologicalClosure).trans_eq H) bot_le
  exact (Submodule.orthogonal_eq_bot_iff.mp hc').ge

theorem derivative_iff_mode (hzero : ∀ u, U 0 u = u)
    (hadd : ∀ s t u, U (s + t) u = U s (U t u)) (k : ℤ) (u : E) :
    HasDerivAt (fun s : ℝ ↦ U (s : Angle) u) ((Complex.I * (k : ℂ)) • u) 0 ↔
      u ∈ Modes U k := by
  constructor
  · intro h
    have hder (t : ℝ) : HasDerivAt (fun s : ℝ ↦ U (s : Angle) u)
        ((Complex.I * (k : ℂ)) • U (t : Angle) u) t := by
      have h' := (((U (t : Angle)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 h
      have h'' := h'.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
      convert h'' using 1
      · ext s
        change U (s : Angle) u = U (t : Angle) (U ((s - t : ℝ) : Angle) u)
        have hs : t + (s - t) = s := by abel
        rw [← hadd, ← AddCircle.coe_add, hs]
      · change _ = (1 : ℝ) • U (t : Angle) ((Complex.I * (k : ℂ)) • u)
        rw [one_smul, map_smul]
    let f := fun t : ℝ ↦ fourier (-k) (t : Angle) • U (t : Angle) u
    have hf (t : ℝ) : HasDerivAt f 0 t := by
      refine ((character_derivative (-k) t).smul (hder t)).congr_deriv ?_
      simp only [Int.cast_neg, mul_neg, neg_mul, neg_smul, smul_smul]
      rw [mul_comm (fourier (-k) (t : Angle)), add_neg_cancel]
    have hconst (t : ℝ) : f t = u := by
      rw [is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt) (fun t ↦ (hf t).deriv)
        t 0]
      simp [f, hzero]
    intro z
    induction z using QuotientAddGroup.induction_on with
    | _ t =>
      have ht := congrArg (fun x : E ↦ fourier k (t : Angle) • x) (hconst t)
      change fourier k (t : Angle) • (fourier (-k) (t : Angle) • U (t : Angle) u) =
        fourier k (t : Angle) • u at ht
      simpa only [smul_smul, ← fourier_add, add_neg_cancel, fourier_zero, one_smul] using ht
  · intro h
    change ∀ t : Angle, U t u = fourier k t • u at h
    simp_rw [h]
    convert (character_derivative k 0).smul_const u using 1
    simp

end FourierCore
namespace OMA.S_mo_406806

section

variable {B M : Type*} [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace B M]
    {I : ModelWithCorners ℝ Model B} [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [MeasurableSpace M] (F : OrientedFrame (M := M) I) (ν : Measure M)

omit [TopologicalSpace M] in
private theorem anglePreserving [SFinite ν] (t : Angle) :
    MeasurePreserving (rotateAngle (M := M) t) (ν.prod arcMeasure)
      (ν.prod arcMeasure) := by
  exact (MeasurePreserving.id ν).prod (measurePreserving_add_left arcMeasure t)

private theorem rotationPreserving [SFinite ν] (t : Angle) :
    MeasurePreserving (rotation F t) (liouville F ν) (liouville F ν) := by
  have h₁ : MeasurePreserving F.param (ν.prod arcMeasure) (liouville F ν) :=
    ⟨F.param.measurable, rfl⟩
  have h₂ := h₁.symm
  exact h₁.comp ((anglePreserving ν t).comp h₂)

variable [SFinite ν]

theorem pullback_zero (u : Lp ℂ 2 (liouville F ν)) : pullback F ν 0 u = u := by
  have h : rotation F 0 = id := by funext p; simp [rotation, rotateAngle]
  change Lp.compMeasurePreserving (rotation F 0) _ u = u
  simp [h]

theorem pullback_add (s t : Angle) (u : Lp ℂ 2 (liouville F ν)) :
    pullback F ν (s + t) u = pullback F ν s (pullback F ν t u) := by
  have h : rotation F (s + t) = rotation F t ∘ rotation F s := by
    funext p
    simp [rotation, rotateAngle, add_left_comm, add_assoc]
  change Lp.compMeasurePreserving (rotation F (s + t)) _ u =
    Lp.compMeasurePreserving (rotation F s) _ (Lp.compMeasurePreserving (rotation F t) _ u)
  rw [← Lp.compMeasurePreserving_comp_apply]
  congr

variable [BorelSpace M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsLocallyFiniteMeasure ν]

theorem pullback_continuous (u : Lp ℂ 2 (liouville F ν)) :
    Continuous (fun t ↦ pullback F ν t u) := by
  let w : Lp ℂ 2 (ν.prod arcMeasure) :=
    Lp.compMeasurePreserving F.param ⟨F.param.measurable, rfl⟩ u
  let V : Lp ℂ 2 (liouville F ν) →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod arcMeasure) :=
    Lp.compMeasurePreservingₗᵢ ℂ F.param ⟨F.param.measurable, rfl⟩
  let r : Angle → C(M × Angle, M × Angle) :=
    ContinuousMap.curry ⟨fun q ↦ rotateAngle q.1 q.2, by dsimp [rotateAngle]; fun_prop⟩
  have hc := Continuous.compMeasurePreservingLp (f := fun _ : Angle ↦ w) (g := r)
    continuous_const (ContinuousMap.continuous _) (anglePreserving ν) (by simp)
  apply V.isometry.isEmbedding.continuous_iff.mpr
  convert hc using 1
  funext t
  have h : rotation F t ∘ F.param = F.param ∘ rotateAngle t := by
    funext p
    simp [rotation]
  have hm : MeasurePreserving F.param (ν.prod arcMeasure) (liouville F ν) :=
    ⟨F.param.measurable, rfl⟩
  change Lp.compMeasurePreserving F.param hm
      (Lp.compMeasurePreserving (rotation F t) (rotationPreserving F ν t) u) =
    Lp.compMeasurePreserving (rotateAngle t) (anglePreserving ν t)
      (Lp.compMeasurePreserving F.param hm u)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  congr


end

end OMA.S_mo_406806

theorem OMA.solution : type_of% @OMA.S_mo_406806.main := by
  intro boundary M _ _ _ _ _ _ _ _ _ F ν _ _
  let model := surfaceModel boundary
  have : LocallyCompactSpace (SurfaceChart boundary) := model.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (SurfaceChart boundary) M
  let U := pullback F ν
  let H := FourierCore.Modes U
  have hzero := pullback_zero F ν
  have hadd := pullback_add F ν
  have hclosed (k : ℤ) := FourierCore.modes_closed U k
  have heq (k : ℤ) (u : Lp ℂ 2 (liouville F ν)) : u ∈ Mode F ν k ↔ u ∈ H k :=
    FourierCore.derivative_iff_mode U hzero hadd k u
  have hsets (k : ℤ) : Mode F ν k = (H k : Set _) := Set.ext (heq k)
  have hortho := FourierCore.modes_orthogonal U
  refine ⟨fun k ↦ hsets k ▸ hclosed k, ?_, ?_⟩
  · intro j k hjk u hu v hv
    exact hortho hjk ⟨u, (heq j u).mp hu⟩ ⟨v, (heq k v).mp hv⟩
  · have (k : ℤ) : CompleteSpace (H k) := (hclosed k).completeSpace_coe
    have htotal := FourierCore.modes_total U hzero hadd (pullback_continuous F ν)
    have hs := IsHilbertSum.mkInternal H hortho htotal
    intro u
    let w := hs.linearIsometryEquiv u
    refine ⟨fun k ↦ (w k : Lp ℂ 2 (liouville F ν)), fun k ↦ (heq k _).mpr (w k).property, ?_⟩
    have hw := hs.hasSum_linearIsometryEquiv_symm w
    rw [show hs.linearIsometryEquiv.symm w = u from hs.linearIsometryEquiv.symm_apply_apply u] at hw
    exact hw


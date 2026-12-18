import OMAStatements.S_mo_303540

open MeasureTheory Representation
open OMA.S_mo_303540

namespace OMA.P_mo_303540

noncomputable section

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

local instance : Measure.IsMulLeftInvariant (compactHaar H) := by
  unfold compactHaar
  infer_instance

omit [T2Space H] in
lemma compactHaar_univ : compactHaar H Set.univ = 1 := by
  unfold compactHaar
  exact Measure.haarMeasure_self

local instance : IsProbabilityMeasure (compactHaar H) :=
  ⟨compactHaar_univ⟩

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ H V) (σ : Representation ℂ H W)

/-- Conjugation on continuous linear maps, as a continuous linear operator. -/
def homOperator (h : H) : (V →L[ℂ] W) →L[ℂ] (V →L[ℂ] W) :=
  (ContinuousLinearMap.compL ℂ V W W (σ h).toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ V V W).flip (ρ h⁻¹).toContinuousLinearMap)

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] in
lemma homOperator_apply (h : H) (f : V →L[ℂ] W) (v : V) :
    homOperator ρ σ h f v = σ h (f (ρ h⁻¹ v)) := rfl

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] in
lemma homOperator_mul_apply (g h : H) (f : V →L[ℂ] W) :
    homOperator ρ σ g (homOperator ρ σ h f) = homOperator ρ σ (g * h) f := by
  ext v
  simp only [homOperator_apply, mul_inv_rev, map_mul, Module.End.mul_apply]

omit [T2Space H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H] in
lemma continuous_homOperator (hρ : ContinuousAction ρ) (hσ : ContinuousAction σ) :
    Continuous (homOperator ρ σ) := by
  exact ((ContinuousLinearMap.compL ℂ V W W).continuous.comp hσ).clm_comp
    ((ContinuousLinearMap.compL ℂ V V W).flip.continuous.comp (hρ.comp continuous_inv))

local instance homEndNorm :
    NormedAddCommGroup ((V →L[ℂ] W) →L[ℂ] (V →L[ℂ] W)) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance homEndContinuousENorm :
    ContinuousENorm ((V →L[ℂ] W) →L[ℂ] (V →L[ℂ] W)) :=
  SeminormedAddGroup.toContinuousENorm

lemma integrable_homOperator (hρ : ContinuousAction ρ) (hσ : ContinuousAction σ) :
    Integrable (homOperator ρ σ) (compactHaar H) := by
  rw [← integrableOn_univ]
  exact (continuous_homOperator ρ σ hρ hσ).continuousOn.integrableOn_compact isCompact_univ

def averagedOperator : (V →L[ℂ] W) →L[ℂ] (V →L[ℂ] W) :=
  ∫ h, homOperator ρ σ h ∂compactHaar H

lemma averagedOperator_apply (hρ : ContinuousAction ρ) (hσ : ContinuousAction σ)
    (f : V →L[ℂ] W) :
    averagedOperator ρ σ f = ∫ h, homOperator ρ σ h f ∂compactHaar H :=
  ContinuousLinearMap.integral_apply (integrable_homOperator ρ σ hρ hσ) f

lemma averagedOperator_fixed (hρ : ContinuousAction ρ) (hσ : ContinuousAction σ)
    (g : H) (f : V →L[ℂ] W) :
    homOperator ρ σ g (averagedOperator ρ σ f) = averagedOperator ρ σ f := by
  rw [averagedOperator_apply ρ σ hρ hσ,
    ← (homOperator ρ σ g).integral_comp_comm
      ((integrable_homOperator ρ σ hρ hσ).apply_continuousLinearMap f)]
  simp_rw [homOperator_mul_apply]
  exact integral_mul_left_eq_self (μ := compactHaar H)
    (fun h => homOperator ρ σ h f) g

def linearize (A : (V →L[ℂ] W) →L[ℂ] (V →L[ℂ] W)) :
    Module.End ℂ (V →ₗ[ℂ] W) :=
  (LinearMap.toContinuousLinearMap :
    (V →ₗ[ℂ] W) ≃ₗ[ℂ] (V →L[ℂ] W)).symm.conj A.toLinearMap

omit [FiniteDimensional ℂ W] in
lemma linearize_apply (A : (V →L[ℂ] W) →L[ℂ] (V →L[ℂ] W))
    (f : V →ₗ[ℂ] W) (v : V) :
    linearize A f v = A f.toContinuousLinearMap v := rfl

lemma linearize_homOperator (g : H) :
    linearize (homOperator ρ σ g) = linHom ρ σ g := by
  ext f v
  rw [linearize_apply, homOperator_apply, linHom_apply]
  rfl

lemma average_integral_eval (hρ : ContinuousAction ρ) (hσ : ContinuousAction σ)
    (f : V →ₗ[ℂ] W) (v : V) :
    linearize (averagedOperator ρ σ) f v =
      ∫ h, homOperator ρ σ h f.toContinuousLinearMap v ∂compactHaar H := by
  rw [linearize_apply, averagedOperator_apply ρ σ hρ hσ,
    ContinuousLinearMap.integral_apply]
  exact (integrable_homOperator ρ σ hρ hσ).apply_continuousLinearMap f.toContinuousLinearMap

lemma isProj_averaged (hρ : ContinuousAction ρ) (hσ : ContinuousAction σ) :
    LinearMap.IsProj (linHom ρ σ).invariants (linearize (averagedOperator ρ σ)) := by
  constructor
  · intro f g
    ext v
    rw [← linearize_homOperator, linearize_apply]
    change homOperator ρ σ g (averagedOperator ρ σ f.toContinuousLinearMap) v =
      averagedOperator ρ σ f.toContinuousLinearMap v
    rw [averagedOperator_fixed ρ σ hρ hσ]
  · intro f hf
    ext v
    rw [average_integral_eval ρ σ hρ hσ]
    have he (h : H) : homOperator ρ σ h f.toContinuousLinearMap v = f v := by
      rw [← linearize_apply, linearize_homOperator, hf h]
    simp_rw [he, integral_const]
    simp [Measure.real]

lemma character_integral (hρ : ContinuousAction ρ) (hσ : ContinuousAction σ) :
    (∫ h, σ.character h * ρ.character h⁻¹ ∂compactHaar H) =
      (Module.finrank ℂ (IntertwiningMap ρ σ) : ℂ) := by
  let E := V →L[ℂ] W
  let : FiniteDimensional ℂ E :=
    FiniteDimensional.of_injective
      (LinearMap.toContinuousLinearMap : (V →ₗ[ℂ] W) ≃ₗ[ℂ] E).symm.toLinearMap
      (LinearEquiv.injective _)
  let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ E).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  have tr (A : E →L[ℂ] E) :
      L A = LinearMap.trace ℂ (V →ₗ[ℂ] W) (linearize A) :=
    (LinearMap.trace_conj' _ _).symm
  calc
    _ = ∫ h, L (homOperator ρ σ h) ∂compactHaar H := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun h => by
        change σ.character h * ρ.character h⁻¹ = L (homOperator ρ σ h)
        rw [tr, linearize_homOperator]
        exact (mul_comm _ _).trans (char_linHom ρ σ h).symm
    _ = L (averagedOperator ρ σ) := by
      unfold averagedOperator
      exact ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) L
        (integrable_homOperator ρ σ hρ hσ)
    _ = _ := by
      rw [tr, (isProj_averaged ρ σ hρ hσ).trace,
        (invariantsEquivIntertwiningMap ρ σ).finrank_eq]

lemma semisimple (hρ : ContinuousAction ρ) : IsSemisimpleRepresentation ρ := by
  constructor
  intro S
  obtain ⟨T, hT⟩ := exists_isCompl S.toSubmodule
  let p := S.toSubmodule.projectionOnto T hT
  let τ := S.toRepresentation
  have hp (v : S.toSubmodule) : p v = v :=
    S.toSubmodule.projectionOnto_apply_left hT v
  have hτ : ContinuousAction τ := by
    have he (g : H) : (τ g).toContinuousLinearMap =
        p.toContinuousLinearMap.comp ((ρ g).toContinuousLinearMap.comp S.toSubmodule.subtypeL) := by
      apply ContinuousLinearMap.ext
      intro v
      exact (hp (τ g v)).symm
    simp only [ContinuousAction, he]
    exact (hρ.clm_comp_const S.toSubmodule.subtypeL).const_clm_comp p.toContinuousLinearMap
  let f := linearize (averagedOperator ρ τ) p
  have hf : f ∈ (linHom ρ τ).invariants := (isProj_averaged ρ τ hρ hτ).1 p
  let u := (invariantsEquivIntertwiningMap ρ τ) ⟨f, hf⟩
  have hu (v : S.toSubmodule) : f v = v := by
    dsimp only [f]
    rw [average_integral_eval ρ τ hρ hτ]
    have he (h : H) : homOperator ρ τ h p.toContinuousLinearMap v = v := by
      rw [homOperator_apply]
      change τ h (p (τ h⁻¹ v : S.toSubmodule)) = v
      rw [hp, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [he, integral_const]
    simp [Measure.real]
  refine ⟨u.ker, ?_⟩
  have hc : IsCompl S.toSubmodule u.ker.toSubmodule := LinearMap.isCompl_of_proj hu
  rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hc ⊢
  exact ⟨Subrepresentation.toSubmodule_injective hc.1,
    Subrepresentation.toSubmodule_injective hc.2⟩

end

end OMA.P_mo_303540

theorem OMA.solution : type_of% @OMA.S_mo_303540.main := by
  intro G H _ _ _ _ _ _ i n ρ hρ
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  refine ⟨OMA.P_mo_303540.semisimple (ρ.comp i) hρ, ?_⟩
  intro m σ hσ _
  exact OMA.P_mo_303540.character_integral σ (ρ.comp i) hσ hρ

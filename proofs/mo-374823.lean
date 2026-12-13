import OMAStatements.S_mo_374823
import Mathlib

namespace O14w

open Bundle
open scoped ContDiff Manifold

theorem scale_mdiff {B H E F : Type*}
    [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ModelWithCorners ℝ E H)
    (V : B → Type*) [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [IsManifold I ∞ B] [ContMDiffVectorBundle ∞ F V I] (q0 : ℝ × TotalSpace F V) :
    MDifferentiableAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F))
      (fun q : ℝ × TotalSpace F V => OMA.S_mo_374823.scale q.1 q.2) q0 := by
  rw [mdifferentiableAt_totalSpace]
  constructor
  · show MDifferentiableAt _ _ (fun q : ℝ × TotalSpace F V => q.2.proj) q0
    exact (Bundle.mdifferentiable_proj (IB := I) (F := F) V q0.2).comp q0 mdifferentiableAt_snd
  · set e := trivializationAt F V q0.2.proj with he
    have hid := ((mdifferentiableAt_totalSpace (IB := I) (IM := I.prod 𝓘(ℝ, F)) (F := F) (E := V) id
      (x₀ := q0.2)).1 mdifferentiableAt_id).2
    have h2 : MDifferentiableAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) 𝓘(ℝ, F)
        (fun q : ℝ × TotalSpace F V => (e q.2).2) q0 :=
      hid.comp q0 mdifferentiableAt_snd
    have h3 : MDifferentiableAt (𝓘(ℝ).prod (I.prod 𝓘(ℝ, F))) 𝓘(ℝ, F)
        (fun q : ℝ × TotalSpace F V => q.1 • (e q.2).2) q0 :=
      MDifferentiableAt.fun_smul mdifferentiableAt_fst h2
    refine h3.congr_of_eventuallyEq ?_
    have hopen : IsOpen ((fun q : ℝ × TotalSpace F V => q.2.proj) ⁻¹' e.baseSet) :=
      e.open_baseSet.preimage ((FiberBundle.continuous_proj F V).comp continuous_snd)
    have hmem : q0 ∈ (fun q : ℝ × TotalSpace F V => q.2.proj) ⁻¹' e.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' _
    filter_upwards [hopen.mem_nhds hmem] with q hq
    have hlin := (e.linear ℝ hq).map_smul q.1 q.2.snd
    simp only [OMA.S_mo_374823.scale]
    exact hlin

end O14w

open Bundle in
open scoped ContDiff Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_374823.main := by
  intro B H E F _ _ _ _ _ _ _ I V _ _ _ _ _ _ _ _ f s y hf hs v
  have hfd := hf.mdifferentiableAt (by simp)
  have hsd := hs.mdifferentiableAt (by simp)
  have hG := O14w.scale_mdiff I V (f y, Bundle.TotalSpace.mk' F y (s y))
  have hcomp : (fun x ↦ OMA.S_mo_374823.scale (f x) (Bundle.TotalSpace.mk' F x (s x))) =
      (fun q : ℝ × Bundle.TotalSpace F V => OMA.S_mo_374823.scale q.1 q.2) ∘
        (fun x => (f x, Bundle.TotalSpace.mk' F x (s x))) := rfl
  rw [hcomp]
  refine (mfderiv_comp_apply y hG (hfd.prodMk hsd) v).trans ?_
  rw [hfd.mfderiv_prod hsd, mfderiv_prod_eq_add_apply hG]
  congr 1
  rw [← ContinuousLinearMap.map_smul]
  congr 1
  exact (@mul_one ℝ _ (mfderiv I 𝓘(ℝ) f y v)).symm

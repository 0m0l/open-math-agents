import OMAStatements.S_mo_252641
import Mathlib

-- Problem: mo-252641
-- Upstream: https://mathoverflow.net/questions/252641
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Module MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported
open OMA.S_mo_252641

namespace OMA.Aux_mo_252641

lemma tested {E Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    (P : E →ₗ[ℝ] Dual ℝ Z) (L : Dual ℝ E) :
    Tested P L ↔ ∃ z, ∀ e, L e = P e z := by
  unfold Tested
  rw [induced_to_pi]
  change (@Continuous E ℝ (⨅ z, TopologicalSpace.induced (P.flip z) inferInstance) _ L) ↔ _
  rw [← LinearMap.mem_span_iff_continuous (f := fun z => P.flip z)]
  change L ∈ Submodule.span ℝ (LinearMap.range P.flip : Set (Dual ℝ E)) ↔ _
  rw [Submodule.span_eq]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, fun e => (LinearMap.congr_fun hz e).symm⟩,
    fun ⟨z, hz⟩ => ⟨z, LinearMap.ext fun e => (hz e).symm⟩⟩

end OMA.Aux_mo_252641

theorem OMA.solution : type_of% @OMA.S_mo_252641.main := by
  intro U V W _ _ _ _ _ _ b d hd
  refine ⟨?_, ?_, OMA.Aux_mo_252641.tested (E := ↥(ClosedForms b)) (Z := ↥(LinearMap.ker d)) (pairing b d), ?_, ?_⟩
  · intro l
    constructor
    · intro h
      obtain ⟨a, ha⟩ := LinearMap.dualMap_surjective_of_injective
        (LinearMap.ker d).subtype_injective l
      refine ⟨⟨a, (Submodule.mem_dualAnnihilator _).mpr ?_⟩, ha⟩
      rintro _ ⟨u, rfl⟩
      let z : LinearMap.ker d := ⟨b u, LinearMap.congr_fun hd u⟩
      exact (LinearMap.congr_fun ha z).trans (h z ⟨u, rfl⟩)
    · rintro ⟨a, rfl⟩ z hz
      exact (Submodule.mem_dualAnnihilator _).mp a.property z.val hz
  · intro a a'
    rw [show (∃ η : Dual ℝ W, a.val - a'.val = η.comp d) ↔
        a.val - a'.val ∈ LinearMap.range d.dualMap from
          exists_congr fun _ => eq_comm,
      LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    constructor
    · intro h x hx
      exact sub_eq_zero.mpr (LinearMap.congr_fun h ⟨x, hx⟩)
    · intro h
      exact LinearMap.ext fun z => sub_eq_zero.mp (h z.val z.property)
  · intro z z'
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := LinearMap.range b),
      Submodule.mem_dualCoannihilator]
    simp only [map_sub, sub_eq_zero]
    exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.val a.property⟩
  · intro X _ _ _ _ _ T
    refine ⟨?_, fun μ _ => OMA.Aux_mo_252641.tested (E := C_c(X, ℝ)) (Z := ↥(LinearMap.ker d)) ((pairing b d).comp T)
      (integralPositiveLinearMap μ).toLinearMap, ?_⟩
    · intro z
      constructor
      · intro h
        let F := PositiveLinearMap.mk₀ (((pairing b d).comp T).flip z) h
        refine ⟨RealRMK.rieszMeasure F, ⟨inferInstance, RealRMK.integral_rieszMeasure F⟩, ?_⟩
        rintro μ ⟨hμ, he⟩
        exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
          (he f).trans (RealRMK.integral_rieszMeasure F f).symm
      · rintro ⟨μ, ⟨_, he⟩, _⟩ f hf
        rw [← he f]
        exact integral_nonneg fun x => hf x
    · intro μ z z' g h
      exact forall_congr' fun f => iff_of_eq (congrArg (fun r => pairing b d (T f) z' = r)
        (h (g * f)).symm)

import OMAStatements.S_mo_203943
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_203943.main := by
  intro R _
  refine ⟨fun η hη => ?_, fun z hz => ?_⟩
  · have hm : ∀ (M : Type) [AddCommGroup M] [Module R M] (m : M), η M m = (η R 1) • m := by
      intro M _ _ m
      have := hη R M (LinearMap.toSpanSingleton R M m) 1
      simp only [LinearMap.toSpanSingleton_apply, one_smul] at this
      rw [this]
    refine ⟨?_, hm⟩
    rw [Subring.mem_center_iff]
    intro r
    have h1 : η R r = r * η R 1 := by
      have := (η R).map_smul r 1
      simpa using this
    have h2 : η R r = η R 1 * r := by
      have := hη R R (LinearMap.mulRight R r) 1
      simpa using this
    rw [← h1, ← h2]
  · rw [Subring.mem_center_iff] at hz
    refine ⟨fun M _ _ =>
      { toFun := fun m => z • m
        map_add' := fun a b => smul_add z a b
        map_smul' := fun r m => by
          simp only [RingHom.id_apply, smul_smul, hz r] }, ?_, ?_⟩
    · intro M N _ _ _ _ f m
      simp
    · simp

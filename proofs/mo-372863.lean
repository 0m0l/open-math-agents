import OMAStatements.S_mo_372863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372863.main := by
  refine ⟨ℤ, inferInstance, ℤ, inferInstance, inferInstance, ZMod 2, inferInstance,
    inferInstance, ?_, ?_, ?_⟩
  · rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstance, fun x hx y => ?_⟩
    have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective y
    refine ⟨n, ?_⟩
    rw [h1 x hx]
    simp [hn]
  · exact ⟨(Int.castAddHom (ZMod 2)).toIntLinearMap, ZMod.intCast_surjective⟩
  · intro g
    ext x
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    have h : g x + g x = 0 := by rw [← map_add, h2, map_zero]
    simp only [LinearMap.zero_apply]
    omega

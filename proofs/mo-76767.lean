import OMAStatements.S_mo_76767
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_76767.main := by
  intro K _ TX _ _ _ TY _ _ _ dπ
  have key : Function.Surjective dπ →
      Module.finrank K (LinearMap.ker dπ) + Module.finrank K TY = Module.finrank K TX := by
    intro hs
    have h := LinearMap.finrank_range_add_finrank_ker dπ
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
    omega
  have surj : (∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) → Function.Surjective dπ := by
    rintro ⟨ds, hds⟩ y
    exact ⟨ds y, by simpa using LinearMap.congr_fun hds y⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs := surj h
    have e := key hs
    exact ⟨hs, e, by omega⟩
  · have ns : ¬ Function.Surjective dπ := fun hs => by
      have e := key hs
      omega
    exact ⟨ns, fun h' => ns (surj h')⟩

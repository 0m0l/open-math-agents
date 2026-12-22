import OMAStatements.S_mo_349006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349006.main := by
  intro M Γ J A S F _ _ _ _ _ _ _ _ j sym d e h P
  have hd (x : M) (v : J x) : sym x (d x v) = e x v := by
    exact congrArg (fun f : J x →ₗ[ℝ] S x => f v) (h x)
  constructor
  · constructor
    · rintro ⟨q, hq⟩
      refine ⟨fun x => (q x).comp (e x).symm.toLinearMap, ?_⟩
      intro u x
      simpa using hq u x
    · rintro ⟨Q, hQ⟩
      exact ⟨fun x => (Q x).comp (e x).toLinearMap, hQ⟩
  · constructor
    · rintro ⟨q, hq⟩
      refine ⟨fun x => (q x).comp ((e x).symm.toLinearMap.comp (sym x)), ?_⟩
      intro u x
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hd,
        LinearEquiv.symm_apply_apply] using hq u x
    · rintro ⟨T, hT⟩
      exact ⟨fun x => (T x).comp (d x), hT⟩

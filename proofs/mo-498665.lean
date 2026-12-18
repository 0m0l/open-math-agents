import OMAStatements.S_mo_498665
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_498665 in
theorem OMA.solution : type_of% @OMA.S_mo_498665.main := by
  intro k _ C _
  have cyc : ∀ (x y : C.Obj) (f : C.Hom x y) (g : C.Hom y x),
      univTrace C y (C.comp f g) = univTrace C x (C.comp g f) := by
    intro x y f g
    simp only [univTrace, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨x, y, f, g, rfl⟩
  refine ⟨cyc, ?_⟩
  intro M _ _ τ hτ
  let T : BarZero C →ₗ[k] M := DirectSum.toModule k C.Obj M τ
  have hle : barBoundary C ≤ LinearMap.ker T := by
    unfold barBoundary
    rw [Submodule.span_le]
    rintro v ⟨x, y, f, g, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, T, barZeroIncl,
      DirectSum.toModule_lof]
    rw [hτ, sub_self]
  refine ⟨(barBoundary C).liftQ T hle, ?_, ?_⟩
  · intro x
    ext m
    simp [univTrace, T, barZeroIncl]
  · intro Φ hΦ
    apply Submodule.linearMap_qext
    apply DirectSum.linearMap_ext
    intro x
    ext m
    have := congrArg (fun φ => φ m) (hΦ x)
    simp only [univTrace, LinearMap.coe_comp, Function.comp_apply] at this
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply, T, DirectSum.toModule_lof]
    exact this

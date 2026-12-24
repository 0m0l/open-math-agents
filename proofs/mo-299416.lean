import OMAStatements.S_mo_299416
import Mathlib.LinearAlgebra.Isomorphisms

open OMA.S_mo_299416

theorem OMA.solution : type_of% @OMA.S_mo_299416.main := by
  intro X _ _ Y
  have extend (g : StrongDual ℂ Y) :
      ∃ f : StrongDual ℂ X, restrictDual Y f = g ∧ ‖f‖ = ‖g‖ := by
    obtain ⟨f, hf, hn⟩ := exists_extension_norm_eq Y g
    refine ⟨f, ?_, hn⟩
    ext y
    exact hf y
  have hsurj : Function.Surjective (restrictDual Y) := by
    intro g
    obtain ⟨f, hf, _⟩ := extend g
    exact ⟨f, hf⟩
  have hker : LinearMap.ker (restrictDual Y) = annihilator Y := by
    ext f
    change restrictDual Y f = 0 ↔ ∀ y : Y, f y = 0
    constructor
    · intro hf y
      exact DFunLike.congr_fun hf y
    · intro hf
      ext y
      exact hf y
  have hclosed : IsClosed (annihilator Y : Set (StrongDual ℂ X)) := by
    change IsClosed {f : StrongDual ℂ X | ∀ y : Y, f y = 0}
    rw [show {f : StrongDual ℂ X | ∀ y : Y, f y = 0} =
        ⋂ y : Y, {f : StrongDual ℂ X | f y = 0} by ext f; simp]
    exact isClosed_iInter fun y => isClosed_eq (continuous_eval_const (y : X)) continuous_const
  have hcontract (f : StrongDual ℂ X) : ‖restrictDual Y f‖ ≤ ‖f‖ :=
    (restrictDual Y f).opNorm_le_bound (norm_nonneg _) fun y => f.le_opNorm (y : X)
  let e : (StrongDual ℂ X ⧸ annihilator Y) ≃ₗ[ℂ] StrongDual ℂ Y :=
    ((annihilator Y).quotEquivOfEq _ hker.symm).trans
      ((restrictDual Y).quotKerEquivOfSurjective hsurj)
  have he (f : StrongDual ℂ X) : e (Submodule.Quotient.mk f) = restrictDual Y f := by
    change (restrictDual Y).quotKerEquivOfSurjective hsurj
        ((annihilator Y).quotEquivOfEq _ hker.symm (Submodule.Quotient.mk f)) = _
    rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hnorm (q : StrongDual ℂ X ⧸ annihilator Y) : ‖e q‖ = ‖q‖ := by
    obtain ⟨f, hf, hn⟩ := extend (e q)
    have hq : Submodule.Quotient.mk f = q := e.injective ((he f).trans hf)
    apply le_antisymm
    · apply QuotientAddGroup.le_norm_iff.mpr
      intro g hg
      have hg' : Submodule.Quotient.mk g = q := hg
      rw [← hg', he]
      exact hcontract g
    · rw [← hn, ← hq]
      exact QuotientAddGroup.norm_mk_le_norm
  exact ⟨hclosed, hsurj, hker, ⟨{ toLinearEquiv := e, norm_map' := hnorm }, he⟩⟩

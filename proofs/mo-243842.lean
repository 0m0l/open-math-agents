import OMAStatements.S_mo_243842

-- Problem: modules are quotients of free modules and submodules of injective modules
-- (MathOverflow 243842)
-- Upstream: formal-conjectures statements/mo-243842.lean (declaration OMA.S_mo_243842.main)
-- Credit: @yhay81
-- Free: the linear combination map (M →₀ R) → M is surjective. Injective: Mathlib's
-- EnoughInjectives instance for ModuleCat R (Baer's criterion and the injectivity of ℚ/ℤ-duals).

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_243842.main := by
  intro R M _ _ _
  refine ⟨⟨M, Finsupp.linearCombination R id, fun m => ⟨Finsupp.single m 1, by simp⟩⟩, ?_⟩
  obtain ⟨P⟩ := EnoughInjectives.presentation (ModuleCat.of R M)
  haveI : Injective (ModuleCat.of R P.J) := P.injective
  exact ⟨P.J, inferInstance, inferInstance, Module.injective_module_of_injective_object R P.J,
    P.f.hom, (ModuleCat.mono_iff_injective P.f).mp P.mono⟩

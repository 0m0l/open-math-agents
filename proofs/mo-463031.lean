import OMAStatements.S_mo_463031
import Mathlib
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_463031.main := by
  intro C _ _ D _ _ P _ Q _ _ X Y φ
  obtain ⟨r, hr⟩ := Localization.exists_rightFraction Q P.isoModSerre φ
  let s := r.s
  let f := r.f
  have hs : IsIso (Q.map s) := Localization.inverts Q P.isoModSerre s r.hs
  have eqn : Q.map s ≫ φ = Q.map f := by simp [hr, MorphismProperty.RightFraction.map, s, f]
  haveI : PreservesFiniteLimits Q := by exact ObjectProperty.SerreClassLocalization.preservesFiniteLimits Q P
  haveI : PreservesFiniteColimits Q := by exact ObjectProperty.SerreClassLocalization.preservesFiniteColimits Q P
  refine ⟨_, s, f, r.hs, eqn, ?_, ?_⟩
  · have h : (Q.map (kernel.ι f) ≫ Q.map s) ≫ φ = 0 := by rw [Category.assoc, eqn, ← Q.map_comp]; simp
    refine ⟨h, ⟨KernelFork.IsLimit.ofι' _ _ (fun g hg => ?_)⟩⟩
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit Q f) (g ≫ inv (Q.map s)) (by rw [Category.assoc, ← eqn]; simpa using hg)
    change l ≫ Q.map (kernel.ι f) = _ at hl
    exact ⟨l, by rw [← Category.assoc, hl]; simp⟩
  · have h : φ ≫ Q.map (cokernel.π f) = 0 := by
      apply (cancel_epi (Q.map s)).1
      rw [← Category.assoc, eqn, ← Q.map_comp]; simp
    refine ⟨h, ⟨CokernelCofork.IsColimit.ofπ' _ _ (fun g hg => ?_)⟩⟩
    exact CokernelCofork.IsColimit.desc' (isColimitOfHasCokernelOfPreservesColimit Q f) g (by rw [← eqn, Category.assoc, hg]; simp)

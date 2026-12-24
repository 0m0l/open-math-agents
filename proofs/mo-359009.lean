import OMAStatements.S_mo_359009
import Mathlib
-- ID: mo-359009
-- UTC: 2026-12-22T16:16:10Z
-- SHA: 59544bd24c8f7ab13454b7eb81388072b192c3e6
-- Model: unknown

theorem OMA.solution : type_of% @OMA.S_mo_359009.main := by
  intro H K X _ _ _ _ _ _ p fiber psi h₁ h₂
  have hs : fiber = 0 ↔ Function.Surjective p.dualMap := by
    constructor
    · intro hz f
      apply (h₁ f).mp
      simp [hz]
    · intro surj
      by_contra hn
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ hn
      have hzero : f fiber = 0 := (h₁ f).mpr (surj f)
      exact one_ne_zero (hf.symm.trans hzero)
  refine ⟨hs, hs.symm.trans ?_, hs.trans LinearMap.dualMap_surjective_iff⟩
  constructor
  · intro hz he
    obtain ⟨f, hf⟩ := (h₂ 1).mp he
    simp [hz] at hf
  · intro he
    by_contra hn
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ hn
    exact he ((h₂ 1).mpr ⟨f, hf⟩)

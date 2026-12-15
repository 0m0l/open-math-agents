import OMAStatements.S_mo_363689
import Mathlib

-- Problem: The action of a subgroup of the torsion group of elliptic curves on integral points?
-- Upstream: formal-conjectures statements/mo-363689.lean:0 (declaration OMA.S_mo_363689.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  have ht : OMA.S_mo_363689.W.toAffine.Nonsingular (3 / 4 : ℚ) (-3 / 8) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  have h1 : OMA.S_mo_363689.W.toAffine.Nonsingular (1 : ℚ) (1) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  have h2 : OMA.S_mo_363689.W.toAffine.Nonsingular (1 : ℚ) (-2) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  have h3 : OMA.S_mo_363689.W.toAffine.Nonsingular (35 : ℚ) (188) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  have h4 : OMA.S_mo_363689.W.toAffine.Nonsingular (35 : ℚ) (-223) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    norm_num [OMA.S_mo_363689.W]
  refine ⟨?_, ht, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, OMA.S_mo_363689.W]
  · exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      (by norm_num [WeierstrassCurve.Affine.negY, OMA.S_mo_363689.W])
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num), WeierstrassCurve.Affine.Point.some.injEq]
    rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
    norm_num [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, OMA.S_mo_363689.W]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num), WeierstrassCurve.Affine.Point.some.injEq]
    rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
    norm_num [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, OMA.S_mo_363689.W]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num), WeierstrassCurve.Affine.Point.some.injEq]
    rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
    norm_num [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, OMA.S_mo_363689.W]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num), WeierstrassCurve.Affine.Point.some.injEq]
    rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
    norm_num [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, OMA.S_mo_363689.W]


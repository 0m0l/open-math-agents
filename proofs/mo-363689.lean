import OMAStatements.S_mo_363689
import Mathlib

namespace OMA.P_mo_363689
open WeierstrassCurve WeierstrassCurve.Affine OMA.S_mo_363689

theorem ns (x y : ℚ) (h : y ^ 2 + x * y = x ^ 3 - x ^ 2 + 8 * x - 6)
    (h2 : y - (3 * x ^ 2 - 2 * x + 8) ≠ 0 ∨ 2 * y + x ≠ 0) : W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', Affine.equation_iff']
  refine ⟨?_, ?_⟩
  · simp only [W]; linear_combination h
  · simp only [W]
    rcases h2 with h2 | h2
    · left; contrapose! h2; linear_combination h2
    · right; contrapose! h2; linear_combination h2

end OMA.P_mo_363689

open WeierstrassCurve WeierstrassCurve.Affine OMA.S_mo_363689 OMA.P_mo_363689 in
theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  refine ⟨?_, ns _ _ (by norm_num) (by norm_num), ns _ _ (by norm_num) (by norm_num),
    ns _ _ (by norm_num) (by norm_num), ns _ _ (by norm_num) (by norm_num),
    ns _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  · exact Affine.Point.add_self_of_Y_eq (by simp only [Affine.negY, W]; norm_num)
  all_goals
    rw [Affine.Point.add_some (by simp only [Affine.negY, W]; norm_num)]
    simp only [Affine.Point.some.injEq]
    rw [Affine.slope_of_X_ne (by norm_num)]
    simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, W]
    norm_num

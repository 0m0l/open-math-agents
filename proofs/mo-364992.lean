import OMAStatements.S_mo_364992
import Mathlib

/-!
Subtracting the two circle equations gives d (2x - d) = 0, so x = d/2; then
y^2 = 1 - d^2/4 = (sqrt (1 - d^2/4))^2, whence y = ± sqrt. The converse is a direct substitution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hs := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = d / 2 := by
      have h3 : d * (2 * x - d) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · linarith
    subst hx
    refine ⟨rfl, ?_⟩
    have hy : y ^ 2 = (Real.sqrt (1 - d ^ 2 / 4)) ^ 2 := by linear_combination h1 - hs
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hy
  · rintro ⟨rfl, hy⟩
    rcases hy with rfl | rfl <;> constructor <;> linear_combination hs

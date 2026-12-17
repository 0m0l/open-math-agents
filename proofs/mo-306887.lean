import OMAStatements.S_mo_306887
import Mathlib

/-!
Each term a i ^ 2 / l i is nonnegative, so R is at least 1 / g > 0.
Hence 1 / R > 0 and 1 / R ≤ 1 / (1 / g) = g.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  dsimp only
  have hs : 0 ≤ ∑ i, a i ^ 2 / l i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have hg' : 0 < 1 / g := one_div_pos.2 hg
  constructor
  · exact one_div_pos.2 (by linarith)
  · calc 1 / ((∑ i, a i ^ 2 / l i) + 1 / g) ≤ 1 / (1 / g) :=
          one_div_le_one_div_of_le hg' (by linarith)
      _ = g := one_div_one_div g

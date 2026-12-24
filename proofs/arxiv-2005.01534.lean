import OMAStatements.S_arxiv_2005_01534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_01534.main := by
  intro a b c d lam ha hb hc hd hq ht
  have hy : a * c / (b ^ 2 * d) - a ^ 2 * c / (b ^ 3 * d) - 1
      = (a * b * c - a ^ 2 * c - b ^ 3 * d) / (b ^ 3 * d) := by
    field_simp
  have h1 : (a ^ 2 * c / (b ^ 3 * d)) + (a * c / (b ^ 2 * d) - a ^ 2 * c / (b ^ 3 * d) - 1) + 1
      = a * c / (b ^ 2 * d) := by ring
  have key : OMA.S_arxiv_2005_01534.p (a ^ 2 * c / (b ^ 3 * d))
      (a * c / (b ^ 2 * d) - a ^ 2 * c / (b ^ 3 * d) - 1) c (d - c - 1)
        = d ^ 4 / ((a * b * c - a ^ 2 * c - b ^ 3 * d) * (d - c - 1)) := by
    unfold OMA.S_arxiv_2005_01534.p
    rw [h1, hy, show c + (d - c - 1) + 1 = d by ring]
    field_simp
  refine ⟨key, ?_⟩
  rw [key, div_eq_iff (mul_ne_zero hq ht)]
  constructor <;> intro h <;> rw [h] <;> ring

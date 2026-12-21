import OMAStatements.S_mo_316866
import Mathlib

namespace OMA.S_mo_316866.Disproof

/-- The 1-simplex `a₀ b₁` of `E¹ × Δ[1]`. -/
def x : Word 1 1 where
  vertex := ![(0, false), (1, true)]
  ordered := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Appending `a₁` at the end of the last group. -/
def y : Word 1 2 where
  vertex := ![(0, false), (1, true), (1, false)]
  ordered := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

end OMA.S_mo_316866.Disproof

open OMA.S_mo_316866 OMA.S_mo_316866.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316866.main) := by
  intro h
  have := h 1 one_pos 1 1 x y (Fin.last 2)
    (by unfold InStage x; decide) (by unfold InStage x; decide)
    (by unfold Nondegenerate x; decide) (by unfold Nondegenerate y; decide)
    (by unfold AppendedAt x y; decide)
  exact absurd this.2 (lt_irrefl _)

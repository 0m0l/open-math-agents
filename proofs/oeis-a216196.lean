import OMAStatements.S_oeis_a216196
import Mathlib

namespace OMA.P_oeis_a216196

open OMA.S_oeis_a216196

-- Swap rows 7 and 9 in the first OEIS grid, encoding digit d by d - 1.
private def counterexample : Grid :=
  !![0, 1, 2, 3, 4, 5, 6, 7, 8;
     5, 4, 3, 8, 7, 6, 2, 1, 0;
     6, 7, 8, 0, 1, 2, 3, 4, 5;
     1, 2, 0, 4, 5, 3, 7, 8, 6;
     3, 5, 4, 6, 8, 7, 0, 2, 1;
     7, 8, 6, 1, 2, 0, 4, 5, 3;
     8, 6, 7, 2, 0, 1, 5, 3, 4;
     4, 3, 5, 7, 6, 8, 1, 0, 2;
     2, 0, 1, 5, 3, 4, 8, 6, 7]

private theorem counterexample_sudoku : IsSudoku counterexample := by
  unfold IsSudoku
  decide

private theorem counterexample_xooxFree : XooxFree counterexample := by
  unfold XooxFree
  decide

private theorem counterexample_diagonals : diagonalCount counterexample = 33 := by
  decide

end OMA.P_oeis_a216196

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a216196.main) := by
  intro h
  have hle : (33 : ℕ) ≤ 27 :=
    h.2 (show 33 ∈ _ from
      ⟨OMA.P_oeis_a216196.counterexample,
        OMA.P_oeis_a216196.counterexample_sudoku,
        OMA.P_oeis_a216196.counterexample_xooxFree,
        OMA.P_oeis_a216196.counterexample_diagonals⟩)
  omega

import OMAReductions.R_oeis_a284024_R1_H2_R1_H1_R1

/-!
Chai Wah Wu's A284024 describes the axis of Rule 782. This verifies the
finite starting condition in @bobcy2015's reduction. The upstream Rule782
grid supplies generation 22, followed here by three applications of the
original update. The four-generation periodicity remains a separate step.

https://oeis.org/A284024
https://github.com/lefttosolve2/open-math-agents/pull/266304
https://github.com/lefttosolve2/open-math-agents/pull/141230
-/

namespace OMA.A284024DarkShell

open OMA.S_oeis_a284024
open OMA.R_oeis_a284024_R1.Rule782

theorem generation25 : cell 782 25 3 2 = false := by
  rw [cell_succ 24]
  simp only [cell_succ 23, cell_succ 22, cell_eq_gridVal 22 le_rfl]
  decide

end OMA.A284024DarkShell

theorem OMA.solution : OMA.R_oeis_a284024_R1_H2_R1_H1_R1.H1 := by
  intro t hLo hHi hPhase
  have ht : t = 25 := by omega
  exact ht ▸ OMA.A284024DarkShell.generation25

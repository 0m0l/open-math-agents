import OMAStatements.S_oeis_a102379

open OMA.S_oeis_a102379

/-! The claimed identity fails at n = 3: no transpose-symmetric set of cells sums to 6,
so `fixedCount 6 = 0`, while `treeCount 3 > 0`. -/

lemma fixedCount_six : fixedCount 6 = 0 := by
  decide +kernel

lemma treeCount_three_pos : 0 < treeCount 3 := by
  rw [treeCount]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a102379.main) := by
  intro h
  have h3 := (h.2 3 (by norm_num)).1
  rw [show 2 * 3 = 6 by norm_num, fixedCount_six] at h3
  have := treeCount_three_pos
  omega

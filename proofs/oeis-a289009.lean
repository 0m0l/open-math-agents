import OMAStatements.S_oeis_a289009

/-!
# A289009 (as formalized): the band fails

Iterate 33 of the block map on [0, 0] is a fixed point of length 32, so seq k = 0 for k >= 33.
The band at n = 19 forces a 19 >= 33, so a 19 is nonzero and Nat.nth_mem_of_ne_zero gives seq (a 19) = 1.
-/

open OMA.S_oeis_a289009

lemma z (j : ℕ) : seq (33 + j) ≠ 1 := by
  rw [seq, add_comm, Function.iterate_add_apply, Function.iterate_fixed (f := step) (x := step^[33] [0,0]) (by decide), List.getD_eq_default]
  · simp
  · show 32 ≤ _; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289009.main) := by
  rintro ⟨m, h, -, -, hb⟩
  have := (hb 19 (by omega)).2
  norm_num at this
  obtain ⟨j, hj⟩ := Nat.le.dest (by exact_mod_cast (by linarith : (33:ℝ) ≤ a 19))
  exact z j (hj ▸ (Nat.nth_mem_of_ne_zero (by omega : a 19 ≠ 0)).2)

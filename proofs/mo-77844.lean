import OMAStatements.S_mo_77844

open OMA.S_mo_77844

-- Trivial units: boundary m = 0, so the kernel is everything. Otherwise boundary m is a nonzero
-- functional and Module.Dual.finrank_ker_add_one_of_ne_zero gives dimension 3 - 1.
theorem OMA.solution : type_of% @OMA.S_mo_77844.main := fun m => by
  split_ifs with h
  · rw [LinearMap.ker_eq_top.2 (by simp [boundary, h])]; simp
  simpa using Module.Dual.finrank_ker_add_one_of_ne_zero (f := boundary m) fun hz => h fun j => by simpa [boundary, Pi.single_apply, sub_eq_zero] using congr($hz (Pi.single j 1))

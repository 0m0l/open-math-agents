import OMAStatements.S_mo_136556
open OMA.S_mo_136556

-- Same f and d as before, in term mode: summability via Summable.congr with a geometric series,
-- the test identity per coordinate by simp, and the unbounded term via Summable.le_tsum.
theorem OMA.solution : type_of% @OMA.S_mo_136556.main :=
  ⟨(0, 2^·), (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2/4:ℝ)^2 < 1)).congr fun i => by simp [dualTerm, ← div_pow, pow_right_comm _ i], fun n i => if n < i then 0 else if i < n then (0, 2^i) else (2^n/2, 2^n/2), fun n => ⟨⟨fun i h => if_pos h, by simp⟩, fun v w => Finset.sum_congr rfl fun i m => by obtain h | rfl := (Finset.mem_range_succ_iff.1 m).lt_or_eq <;> simp [*, w.2, ← add_mul, lt_asymm]⟩, fun C => (pow_unbounded_of_one_lt (2 * C + 2) one_lt_two).imp fun n _ => (by simp [dualTerm]; nlinarith : C < _).trans_le ((summable_of_ne_finset_zero (s := .range (n+1)) fun i h => by simp_all [dualTerm]).le_tsum n fun _ _ => by simp [dualTerm]; positivity)⟩

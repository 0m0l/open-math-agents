import OMAStatements.S_oeis_a336033

-- Shortened from the upstream argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e365addd0889b331ab5b42500d85b3d84f65a8cb/proofs/oeis-a336033.lean

open OMA.S_oeis_a336033

lemma xl (n : ℕ) : (xPrefix n).length = n := by
  induction n using Nat.twoStepInduction <;> simp_all [xPrefix]

lemma xt (n : ℕ) : x (n + 2) = x (n + 1) ^^^ y (n + 1) := by
  simp [x, y, xPrefix, xl]

lemma xs (n : ℕ) : xPrefix (n + 1) = xPrefix n ++ [x (n + 1)] := by
  cases n <;> simp [x, xPrefix, xl]

lemma xm (n : ℕ) : xPrefix n = (List.range n).map (fun i => x (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xs, ih, List.range_succ, List.map_append]; rfl

lemma tl (m j c : ℕ) : ((List.range' j m).map (fun t => y (t + 1))).foldl (· ^^^ ·) c = c ^^^ x (j + 1) ^^^ x (j + m + 1) := by
  induction m generalizing j c with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, List.map_cons, List.foldl_cons, ih, xt j]
    simp [Nat.xor_assoc, Nat.add_right_comm j 1 m]; rfl

lemma am (n : ℕ) : aPrefix n = (List.range n).map (fun i => y (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [aPrefix, ih, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil]
    congr
    rw [y, Nat.add_sub_cancel, xs, List.take_left' (xl n), xm, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun j hj => ?_
    rw [← List.map_drop, List.range_eq_range', List.drop_range', tl]
    simp [beq_eq_decide, show j + (n - j) = n by have := List.mem_range.1 hj; omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a336033.main := by
  rintro (_|n) h <;> simp_all [a,am,List.range_succ]

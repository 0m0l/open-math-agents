import OMAStatements.S_mo_111361
/- Source: https://mathoverflow.net/questions/111361
Credit: @Kay0k1
Collapse mechanism for an externally countable family of dense requirements: a descending refinement sequence meeting them all. Abstract forcing lemma only, not independence or interpretability in second-order arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_111361.main := by
  intro P _ D dense p
  choose step hs hd using dense
  let f : ℕ → P := Nat.rec p step
  exact ⟨f, rfl, antitone_nat_of_succ_le (fun n => hs n (f n)), fun n => hd n (f n)⟩

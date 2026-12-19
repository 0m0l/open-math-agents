import OMAStatements.S_oeis_a249264

-- The conjecture gives a 441 = a 986 = 121771. a 986 is then a nonzero sInf, so its set is nonempty and
-- a 986 is not in pre 985; but a 441 is in pre (441 + n) for every n by induction.
open OMA.S_oeis_a249264 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a249264.main) := fun h =>
  have g := (h 493 (by simp)).2
  (Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ g)).1 ((h 221 (by simp)).1.trans g.symm ▸
    (fun n => n.rec List.mem_concat_self fun _ => List.mem_append_left _ : ∀ n, a 441 ∈ pre (441 + n)) 544 :)

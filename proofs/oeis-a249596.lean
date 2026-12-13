import OMAStatements.S_oeis_a249596

open OMA.S_oeis_a249596 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a249596.main) := by
  intro h
  have p : period 4 = 6 := IsLeast.csInf_eq ⟨by decide, fun d hd => by
    by_contra! h
    interval_cases d <;> revert hd <;> decide⟩
  have i : a249596 4 ≤ 4 := Nat.sInf_le (by decide)
  norm_num [h,a165781,p] at i

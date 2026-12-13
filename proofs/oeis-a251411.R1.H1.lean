import OMAReductions.R_oeis_a251411_R1

/-!
The reduction already computes `a k` for every `1 ≤ k ≤ 86` (lemmas `a_1` … `a_86`),
and `a 0 = 0` by definition. So `H1` is a case split on `k ≤ 86` followed by evaluating
each concrete value.
-/

namespace OMA.R_oeis_a251411_R1_H1

open OMA.S_oeis_a251411 OMA.R_oeis_a251411_R1

theorem main : OMA.R_oeis_a251411_R1.H1 := by
  intro k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  interval_cases k
  · simp [a]
  · rw [a_1]; decide
  · rw [a_2]; decide
  · rw [a_3]; decide
  · rw [a_4]; decide
  · rw [a_5]; decide
  · rw [a_6]; decide
  · rw [a_7]; decide
  · rw [a_8]; decide
  · rw [a_9]; decide
  · rw [a_10]; decide
  · rw [a_11]; decide
  · rw [a_12]; decide
  · rw [a_13]; decide
  · rw [a_14]; decide
  · rw [a_15]; decide
  · rw [a_16]; decide
  · rw [a_17]; decide
  · rw [a_18]; decide
  · rw [a_19]; decide
  · rw [a_20]; decide
  · rw [a_21]; decide
  · rw [a_22]; decide
  · rw [a_23]; decide
  · rw [a_24]; decide
  · rw [a_25]; decide
  · rw [a_26]; decide
  · rw [a_27]; decide
  · rw [a_28]; decide
  · rw [a_29]; decide
  · rw [a_30]; decide
  · rw [a_31]; decide
  · rw [a_32]; decide
  · rw [a_33]; decide
  · rw [a_34]; decide
  · rw [a_35]; decide
  · rw [a_36]; decide
  · rw [a_37]; decide
  · rw [a_38]; decide
  · rw [a_39]; decide
  · rw [a_40]; decide
  · rw [a_41]; decide
  · rw [a_42]; decide
  · rw [a_43]; decide
  · rw [a_44]; decide
  · rw [a_45]; decide
  · rw [a_46]; decide
  · rw [a_47]; decide
  · rw [a_48]; decide
  · rw [a_49]; decide
  · rw [a_50]; decide
  · rw [a_51]; decide
  · rw [a_52]; decide
  · rw [a_53]; decide
  · rw [a_54]; decide
  · rw [a_55]; decide
  · rw [a_56]; decide
  · rw [a_57]; decide
  · rw [a_58]; decide
  · rw [a_59]; decide
  · rw [a_60]; decide
  · rw [a_61]; decide
  · rw [a_62]; decide
  · rw [a_63]; decide
  · rw [a_64]; decide
  · rw [a_65]; decide
  · rw [a_66]; decide
  · rw [a_67]; decide
  · rw [a_68]; decide
  · rw [a_69]; decide
  · rw [a_70]; decide
  · rw [a_71]; decide
  · rw [a_72]; decide
  · rw [a_73]; decide
  · rw [a_74]; decide
  · rw [a_75]; decide
  · rw [a_76]; decide
  · rw [a_77]; decide
  · rw [a_78]; decide
  · rw [a_79]; decide
  · rw [a_80]; decide
  · rw [a_81]; decide
  · rw [a_82]; decide
  · rw [a_83]; decide
  · rw [a_84]; decide
  · rw [a_85]; decide
  · rw [a_86]; decide

end OMA.R_oeis_a251411_R1_H1

theorem OMA.solution : OMA.R_oeis_a251411_R1.H1 := OMA.R_oeis_a251411_R1_H1.main

-- ci: re-run check-proof

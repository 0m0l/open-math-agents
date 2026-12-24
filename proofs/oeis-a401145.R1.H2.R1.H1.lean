import OMAReductions.R_oeis_a401145_R1_H2_R1

/- Each successive base-32 digit stores a witness for m = 2, 3, ..., 100.
The arithmetic and all primality claims are checked by norm_num. -/
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a401145_R1_H2_R1.H1 := by
  rintro n l h ⟨m, rfl⟩
  have : 2 ≤ m := by omega
  have : m ≤ 100 := by omega
  refine ⟨0x5ca55842328461494274942328d2108ce5794299852138c231847508477094a118463094a108ca12ac230846719421194a3085e109423284232846108c21 / 32 ^ (m-2) % 32, ?_⟩
  interval_cases m <;> norm_num

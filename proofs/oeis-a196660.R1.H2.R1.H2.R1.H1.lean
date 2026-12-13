import OMAReductions.R_oeis_a196660_R1_H2_R1_H2_R1
import Mathlib

-- Proof of step oeis-a196660.R1.H2.R1.H2.R1.H1: finite range 3001..3500 of oeis-a196660.R1.H2.R1.H2
-- Credit: @goldjoshua81-dev
-- Method (Math Forge family factory NPW, forge/factories/gen_npw.py): one explicit witness per n (interval_cases).
-- Every Nat.nth Nat.Prime value used is certified by the odd-only kernel sieve (pmo bitsets + chk2o_sound);
-- totients/sigmas by decide +kernel; primality and arithmetic by norm_num.
-- 500 cases, 0 prime-index facts (max prime -), 0 totient, 0 sigma facts.

namespace OMA.P_oeis_a196660_R1_H2_R1_H2_R1_H1


end OMA.P_oeis_a196660_R1_H2_R1_H2_R1_H1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R1_H2_R1.H1 := by
  intro n h0 h1 h2 h3
  interval_cases n
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨39, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨19, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨31, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨23, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨15, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨25, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨19, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨10, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨26, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨14, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨23, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨29, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨27, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨12, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨19, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨21, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨19, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨25, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨19, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨17, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨13, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨8, ?_⟩
    norm_num
  · refine ⟨11, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨6, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨3, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨7, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨9, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨5, ?_⟩
    norm_num
  · refine ⟨4, ?_⟩
    norm_num
  · refine ⟨1, ?_⟩
    norm_num
  · refine ⟨2, ?_⟩
    norm_num

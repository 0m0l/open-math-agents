import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Two residue classes modulo 16384 whose accelerated Collatz orbit descends after 13 steps:
for r in {4199, 12391}, the 13th iterate of 16384 q + r is 13122 q + c with c < r. -/

namespace CollatzDescent

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem iter_4199 (q : ℕ) : T^[13] (16384 * q + 4199) = 13122 * q + 3364 := by
  have s0 : T (16384 * q + 4199) = 24576 * q + 6299 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 6299) = 36864 * q + 9449 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 9449) = 55296 * q + 14174 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 14174) = 27648 * q + 7087 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 7087) = 41472 * q + 10631 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 10631) = 62208 * q + 15947 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 15947) = 93312 * q + 23921 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 23921) = 139968 * q + 35882 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 35882) = 69984 * q + 17941 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 17941) = 104976 * q + 26912 := by unfold T; split_ifs <;> omega
  have s10 : T (104976 * q + 26912) = 52488 * q + 13456 := by unfold T; split_ifs <;> omega
  have s11 : T (52488 * q + 13456) = 26244 * q + 6728 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 6728) = 13122 * q + 3364 := by unfold T; split_ifs <;> omega
  rw [Function.iterate_succ_apply]
  rw [s0]; rw [Function.iterate_succ_apply]
  rw [s1]; rw [Function.iterate_succ_apply]
  rw [s2]; rw [Function.iterate_succ_apply]
  rw [s3]; rw [Function.iterate_succ_apply]
  rw [s4]; rw [Function.iterate_succ_apply]
  rw [s5]; rw [Function.iterate_succ_apply]
  rw [s6]; rw [Function.iterate_succ_apply]
  rw [s7]; rw [Function.iterate_succ_apply]
  rw [s8]; rw [Function.iterate_succ_apply]
  rw [s9]; rw [Function.iterate_succ_apply]
  rw [s10]; rw [Function.iterate_succ_apply]
  rw [s11]; rw [Function.iterate_succ_apply]
  rw [s12]
  rfl

theorem iter_12391 (q : ℕ) : T^[13] (16384 * q + 12391) = 13122 * q + 9925 := by
  have s0 : T (16384 * q + 12391) = 24576 * q + 18587 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 18587) = 36864 * q + 27881 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 27881) = 55296 * q + 41822 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 41822) = 27648 * q + 20911 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 20911) = 41472 * q + 31367 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 31367) = 62208 * q + 47051 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 47051) = 93312 * q + 70577 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 70577) = 139968 * q + 105866 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 105866) = 69984 * q + 52933 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 52933) = 104976 * q + 79400 := by unfold T; split_ifs <;> omega
  have s10 : T (104976 * q + 79400) = 52488 * q + 39700 := by unfold T; split_ifs <;> omega
  have s11 : T (52488 * q + 39700) = 26244 * q + 19850 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 19850) = 13122 * q + 9925 := by unfold T; split_ifs <;> omega
  rw [Function.iterate_succ_apply]
  rw [s0]; rw [Function.iterate_succ_apply]
  rw [s1]; rw [Function.iterate_succ_apply]
  rw [s2]; rw [Function.iterate_succ_apply]
  rw [s3]; rw [Function.iterate_succ_apply]
  rw [s4]; rw [Function.iterate_succ_apply]
  rw [s5]; rw [Function.iterate_succ_apply]
  rw [s6]; rw [Function.iterate_succ_apply]
  rw [s7]; rw [Function.iterate_succ_apply]
  rw [s8]; rw [Function.iterate_succ_apply]
  rw [s9]; rw [Function.iterate_succ_apply]
  rw [s10]; rw [Function.iterate_succ_apply]
  rw [s11]; rw [Function.iterate_succ_apply]
  rw [s12]
  rfl

end CollatzDescent

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2
  intro T n hn hmem
  simp at hmem
  have hn' : n = 16384 * (n / 16384) + n % 16384 := by omega
  rcases hmem with h | h
  · refine ⟨13, ?_⟩
    rw [h] at hn'
    show CollatzDescent.T^[13] n < n
    rw [hn', CollatzDescent.iter_4199]
    omega
  · refine ⟨13, ?_⟩
    rw [h] at hn'
    show CollatzDescent.T^[13] n < n
    rw [hn', CollatzDescent.iter_12391]
    omega

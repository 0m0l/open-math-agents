import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1: the listed residue classes modulo 16384 descend under the
-- accelerated Collatz map within 13 steps.

/-!
For n = 16384 q + r the parities of the first steps depend on r only, so each step is an affine
map of q; after k steps the value is a q + c with a < 16384 and c < r (or c < 16384 + r when
r <= 2048, where q >= 1). Each step is checked by linear arithmetic.
-/

namespace E1135a

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem d3143 (q : ℕ) : T^[12] (16384 * q + 3143) = 8748 * q + 1679 := by
  have s0 : T (16384 * q + 3143) = 24576 * q + 4715 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 4715) = 36864 * q + 7073 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 7073) = 55296 * q + 10610 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 10610) = 27648 * q + 5305 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 5305) = 41472 * q + 7958 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 7958) = 20736 * q + 3979 := by unfold T; split_ifs <;> omega
  have s6 : T (20736 * q + 3979) = 31104 * q + 5969 := by unfold T; split_ifs <;> omega
  have s7 : T (31104 * q + 5969) = 46656 * q + 8954 := by unfold T; split_ifs <;> omega
  have s8 : T (46656 * q + 8954) = 23328 * q + 4477 := by unfold T; split_ifs <;> omega
  have s9 : T (23328 * q + 4477) = 34992 * q + 6716 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 6716) = 17496 * q + 3358 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 3358) = 8748 * q + 1679 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 3143) = 16384 * q + 3143 := rfl
  have e1 : T^[1] (16384 * q + 3143) = 24576 * q + 4715 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 3143)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 3143) = 36864 * q + 7073 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 3143)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 3143) = 55296 * q + 10610 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 3143)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 3143) = 27648 * q + 5305 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 3143)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 3143) = 41472 * q + 7958 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 3143)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 3143) = 20736 * q + 3979 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 3143)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 3143) = 31104 * q + 5969 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 3143)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 3143) = 46656 * q + 8954 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 3143)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 3143) = 23328 * q + 4477 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 3143)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 3143) = 34992 * q + 6716 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 3143)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 3143) = 17496 * q + 3358 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 3143)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 3143) = 8748 * q + 1679 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 3143)).trans (by rw [e11, s11])
  exact e12

theorem d5191 (q : ℕ) : T^[13] (16384 * q + 5191) = 13122 * q + 4159 := by
  have s0 : T (16384 * q + 5191) = 24576 * q + 7787 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 7787) = 36864 * q + 11681 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 11681) = 55296 * q + 17522 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 17522) = 27648 * q + 8761 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 8761) = 41472 * q + 13142 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 13142) = 20736 * q + 6571 := by unfold T; split_ifs <;> omega
  have s6 : T (20736 * q + 6571) = 31104 * q + 9857 := by unfold T; split_ifs <;> omega
  have s7 : T (31104 * q + 9857) = 46656 * q + 14786 := by unfold T; split_ifs <;> omega
  have s8 : T (46656 * q + 14786) = 23328 * q + 7393 := by unfold T; split_ifs <;> omega
  have s9 : T (23328 * q + 7393) = 34992 * q + 11090 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 11090) = 17496 * q + 5545 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 5545) = 26244 * q + 8318 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 8318) = 13122 * q + 4159 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 5191) = 16384 * q + 5191 := rfl
  have e1 : T^[1] (16384 * q + 5191) = 24576 * q + 7787 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 5191)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 5191) = 36864 * q + 11681 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 5191)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 5191) = 55296 * q + 17522 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 5191)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 5191) = 27648 * q + 8761 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 5191)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 5191) = 41472 * q + 13142 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 5191)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 5191) = 20736 * q + 6571 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 5191)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 5191) = 31104 * q + 9857 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 5191)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 5191) = 46656 * q + 14786 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 5191)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 5191) = 23328 * q + 7393 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 5191)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 5191) = 34992 * q + 11090 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 5191)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 5191) = 17496 * q + 5545 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 5191)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 5191) = 26244 * q + 8318 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 5191)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 5191) = 13122 * q + 4159 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 5191)).trans (by rw [e12, s12])
  exact e13

theorem d6215 (q : ℕ) : T^[13] (16384 * q + 6215) = 13122 * q + 4979 := by
  have s0 : T (16384 * q + 6215) = 24576 * q + 9323 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 9323) = 36864 * q + 13985 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 13985) = 55296 * q + 20978 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 20978) = 27648 * q + 10489 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 10489) = 41472 * q + 15734 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 15734) = 20736 * q + 7867 := by unfold T; split_ifs <;> omega
  have s6 : T (20736 * q + 7867) = 31104 * q + 11801 := by unfold T; split_ifs <;> omega
  have s7 : T (31104 * q + 11801) = 46656 * q + 17702 := by unfold T; split_ifs <;> omega
  have s8 : T (46656 * q + 17702) = 23328 * q + 8851 := by unfold T; split_ifs <;> omega
  have s9 : T (23328 * q + 8851) = 34992 * q + 13277 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 13277) = 52488 * q + 19916 := by unfold T; split_ifs <;> omega
  have s11 : T (52488 * q + 19916) = 26244 * q + 9958 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 9958) = 13122 * q + 4979 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 6215) = 16384 * q + 6215 := rfl
  have e1 : T^[1] (16384 * q + 6215) = 24576 * q + 9323 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 6215)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 6215) = 36864 * q + 13985 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 6215)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 6215) = 55296 * q + 20978 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 6215)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 6215) = 27648 * q + 10489 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 6215)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 6215) = 41472 * q + 15734 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 6215)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 6215) = 20736 * q + 7867 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 6215)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 6215) = 31104 * q + 11801 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 6215)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 6215) = 46656 * q + 17702 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 6215)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 6215) = 23328 * q + 8851 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 6215)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 6215) = 34992 * q + 13277 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 6215)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 6215) = 52488 * q + 19916 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 6215)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 6215) = 26244 * q + 9958 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 6215)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 6215) = 13122 * q + 4979 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 6215)).trans (by rw [e12, s12])
  exact e13

theorem d7239 (q : ℕ) : T^[12] (16384 * q + 7239) = 8748 * q + 3866 := by
  have s0 : T (16384 * q + 7239) = 24576 * q + 10859 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 10859) = 36864 * q + 16289 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 16289) = 55296 * q + 24434 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 24434) = 27648 * q + 12217 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 12217) = 41472 * q + 18326 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 18326) = 20736 * q + 9163 := by unfold T; split_ifs <;> omega
  have s6 : T (20736 * q + 9163) = 31104 * q + 13745 := by unfold T; split_ifs <;> omega
  have s7 : T (31104 * q + 13745) = 46656 * q + 20618 := by unfold T; split_ifs <;> omega
  have s8 : T (46656 * q + 20618) = 23328 * q + 10309 := by unfold T; split_ifs <;> omega
  have s9 : T (23328 * q + 10309) = 34992 * q + 15464 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 15464) = 17496 * q + 7732 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 7732) = 8748 * q + 3866 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 7239) = 16384 * q + 7239 := rfl
  have e1 : T^[1] (16384 * q + 7239) = 24576 * q + 10859 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 7239)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 7239) = 36864 * q + 16289 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 7239)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 7239) = 55296 * q + 24434 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 7239)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 7239) = 27648 * q + 12217 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 7239)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 7239) = 41472 * q + 18326 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 7239)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 7239) = 20736 * q + 9163 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 7239)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 7239) = 31104 * q + 13745 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 7239)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 7239) = 46656 * q + 20618 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 7239)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 7239) = 23328 * q + 10309 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 7239)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 7239) = 34992 * q + 15464 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 7239)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 7239) = 17496 * q + 7732 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 7239)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 7239) = 8748 * q + 3866 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 7239)).trans (by rw [e11, s11])
  exact e12

theorem d11335 (q : ℕ) : T^[12] (16384 * q + 11335) = 8748 * q + 6053 := by
  have s0 : T (16384 * q + 11335) = 24576 * q + 17003 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 17003) = 36864 * q + 25505 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 25505) = 55296 * q + 38258 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 38258) = 27648 * q + 19129 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 19129) = 41472 * q + 28694 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 28694) = 20736 * q + 14347 := by unfold T; split_ifs <;> omega
  have s6 : T (20736 * q + 14347) = 31104 * q + 21521 := by unfold T; split_ifs <;> omega
  have s7 : T (31104 * q + 21521) = 46656 * q + 32282 := by unfold T; split_ifs <;> omega
  have s8 : T (46656 * q + 32282) = 23328 * q + 16141 := by unfold T; split_ifs <;> omega
  have s9 : T (23328 * q + 16141) = 34992 * q + 24212 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 24212) = 17496 * q + 12106 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 12106) = 8748 * q + 6053 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 11335) = 16384 * q + 11335 := rfl
  have e1 : T^[1] (16384 * q + 11335) = 24576 * q + 17003 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 11335)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 11335) = 36864 * q + 25505 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 11335)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 11335) = 55296 * q + 38258 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 11335)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 11335) = 27648 * q + 19129 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 11335)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 11335) = 41472 * q + 28694 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 11335)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 11335) = 20736 * q + 14347 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 11335)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 11335) = 31104 * q + 21521 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 11335)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 11335) = 46656 * q + 32282 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 11335)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 11335) = 23328 * q + 16141 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 11335)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 11335) = 34992 * q + 24212 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 11335)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 11335) = 17496 * q + 12106 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 11335)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 11335) = 8748 * q + 6053 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 11335)).trans (by rw [e11, s11])
  exact e12

theorem d13383 (q : ℕ) : T^[13] (16384 * q + 13383) = 13122 * q + 10720 := by
  have s0 : T (16384 * q + 13383) = 24576 * q + 20075 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 20075) = 36864 * q + 30113 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 30113) = 55296 * q + 45170 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 45170) = 27648 * q + 22585 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 22585) = 41472 * q + 33878 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 33878) = 20736 * q + 16939 := by unfold T; split_ifs <;> omega
  have s6 : T (20736 * q + 16939) = 31104 * q + 25409 := by unfold T; split_ifs <;> omega
  have s7 : T (31104 * q + 25409) = 46656 * q + 38114 := by unfold T; split_ifs <;> omega
  have s8 : T (46656 * q + 38114) = 23328 * q + 19057 := by unfold T; split_ifs <;> omega
  have s9 : T (23328 * q + 19057) = 34992 * q + 28586 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 28586) = 17496 * q + 14293 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 14293) = 26244 * q + 21440 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 21440) = 13122 * q + 10720 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 13383) = 16384 * q + 13383 := rfl
  have e1 : T^[1] (16384 * q + 13383) = 24576 * q + 20075 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 13383)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 13383) = 36864 * q + 30113 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 13383)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 13383) = 55296 * q + 45170 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 13383)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 13383) = 27648 * q + 22585 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 13383)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 13383) = 41472 * q + 33878 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 13383)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 13383) = 20736 * q + 16939 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 13383)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 13383) = 31104 * q + 25409 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 13383)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 13383) = 46656 * q + 38114 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 13383)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 13383) = 23328 * q + 19057 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 13383)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 13383) = 34992 * q + 28586 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 13383)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 13383) = 17496 * q + 14293 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 13383)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 13383) = 26244 * q + 21440 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 13383)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 13383) = 13122 * q + 10720 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 13383)).trans (by rw [e12, s12])
  exact e13

theorem d14407 (q : ℕ) : T^[13] (16384 * q + 14407) = 13122 * q + 11540 := by
  have s0 : T (16384 * q + 14407) = 24576 * q + 21611 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 21611) = 36864 * q + 32417 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 32417) = 55296 * q + 48626 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 48626) = 27648 * q + 24313 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 24313) = 41472 * q + 36470 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 36470) = 20736 * q + 18235 := by unfold T; split_ifs <;> omega
  have s6 : T (20736 * q + 18235) = 31104 * q + 27353 := by unfold T; split_ifs <;> omega
  have s7 : T (31104 * q + 27353) = 46656 * q + 41030 := by unfold T; split_ifs <;> omega
  have s8 : T (46656 * q + 41030) = 23328 * q + 20515 := by unfold T; split_ifs <;> omega
  have s9 : T (23328 * q + 20515) = 34992 * q + 30773 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 30773) = 52488 * q + 46160 := by unfold T; split_ifs <;> omega
  have s11 : T (52488 * q + 46160) = 26244 * q + 23080 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 23080) = 13122 * q + 11540 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 14407) = 16384 * q + 14407 := rfl
  have e1 : T^[1] (16384 * q + 14407) = 24576 * q + 21611 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 14407)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 14407) = 36864 * q + 32417 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 14407)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 14407) = 55296 * q + 48626 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 14407)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 14407) = 27648 * q + 24313 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 14407)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 14407) = 41472 * q + 36470 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 14407)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 14407) = 20736 * q + 18235 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 14407)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 14407) = 31104 * q + 27353 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 14407)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 14407) = 46656 * q + 41030 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 14407)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 14407) = 23328 * q + 20515 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 14407)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 14407) = 34992 * q + 30773 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 14407)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 14407) = 52488 * q + 46160 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 14407)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 14407) = 26244 * q + 23080 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 14407)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 14407) = 13122 * q + 11540 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 14407)).trans (by rw [e12, s12])
  exact e13

theorem d15431 (q : ℕ) : T^[12] (16384 * q + 15431) = 8748 * q + 8240 := by
  have s0 : T (16384 * q + 15431) = 24576 * q + 23147 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 23147) = 36864 * q + 34721 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 34721) = 55296 * q + 52082 := by unfold T; split_ifs <;> omega
  have s3 : T (55296 * q + 52082) = 27648 * q + 26041 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 26041) = 41472 * q + 39062 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 39062) = 20736 * q + 19531 := by unfold T; split_ifs <;> omega
  have s6 : T (20736 * q + 19531) = 31104 * q + 29297 := by unfold T; split_ifs <;> omega
  have s7 : T (31104 * q + 29297) = 46656 * q + 43946 := by unfold T; split_ifs <;> omega
  have s8 : T (46656 * q + 43946) = 23328 * q + 21973 := by unfold T; split_ifs <;> omega
  have s9 : T (23328 * q + 21973) = 34992 * q + 32960 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 32960) = 17496 * q + 16480 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 16480) = 8748 * q + 8240 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 15431) = 16384 * q + 15431 := rfl
  have e1 : T^[1] (16384 * q + 15431) = 24576 * q + 23147 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 15431)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 15431) = 36864 * q + 34721 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 15431)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 15431) = 55296 * q + 52082 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 15431)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 15431) = 27648 * q + 26041 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 15431)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 15431) = 41472 * q + 39062 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 15431)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 15431) = 20736 * q + 19531 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 15431)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 15431) = 31104 * q + 29297 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 15431)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 15431) = 46656 * q + 43946 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 15431)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 15431) = 23328 * q + 21973 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 15431)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 15431) = 34992 * q + 32960 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 15431)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 15431) = 17496 * q + 16480 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 15431)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 15431) = 8748 * q + 8240 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 15431)).trans (by rw [e11, s11])
  exact e12

end E1135a

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn hmem
  change ∃ k : ℕ, E1135a.T^[k] n < n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hq : n = 16384 * (n / 16384) + n % 16384 := by omega
  rcases hmem with h | h | h | h | h | h | h | h
  · rw [h] at hq
    refine ⟨12, ?_⟩
    rw [hq, E1135a.d3143]
    omega
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135a.d5191]
    omega
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135a.d6215]
    omega
  · rw [h] at hq
    refine ⟨12, ?_⟩
    rw [hq, E1135a.d7239]
    omega
  · rw [h] at hq
    refine ⟨12, ?_⟩
    rw [hq, E1135a.d11335]
    omega
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135a.d13383]
    omega
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135a.d14407]
    omega
  · rw [h] at hq
    refine ⟨12, ?_⟩
    rw [hq, E1135a.d15431]
    omega

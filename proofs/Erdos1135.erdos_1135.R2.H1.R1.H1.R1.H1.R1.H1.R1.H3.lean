import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H1.R1.H3: the listed residue classes modulo 16384 descend under the
-- accelerated Collatz map within 13 steps.

/-!
For n = 16384 q + r the parities of the first steps depend on r only, so each step is an affine
map of q; after k steps the value is a q + c with a < 16384 and c < r (or c < 16384 + r when
r <= 2048, where q >= 1). Each step is checked by linear arithmetic.
-/

namespace E1135c

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem d539 (q : ℕ) : T^[13] (16384 * q + 539) = 13122 * q + 433 := by
  have s0 : T (16384 * q + 539) = 24576 * q + 809 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 809) = 36864 * q + 1214 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 1214) = 18432 * q + 607 := by unfold T; split_ifs <;> omega
  have s3 : T (18432 * q + 607) = 27648 * q + 911 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 911) = 41472 * q + 1367 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 1367) = 62208 * q + 2051 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 2051) = 93312 * q + 3077 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 3077) = 139968 * q + 4616 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 4616) = 69984 * q + 2308 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 2308) = 34992 * q + 1154 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 1154) = 17496 * q + 577 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 577) = 26244 * q + 866 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 866) = 13122 * q + 433 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 539) = 16384 * q + 539 := rfl
  have e1 : T^[1] (16384 * q + 539) = 24576 * q + 809 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 539)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 539) = 36864 * q + 1214 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 539)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 539) = 18432 * q + 607 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 539)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 539) = 27648 * q + 911 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 539)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 539) = 41472 * q + 1367 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 539)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 539) = 62208 * q + 2051 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 539)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 539) = 93312 * q + 3077 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 539)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 539) = 139968 * q + 4616 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 539)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 539) = 69984 * q + 2308 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 539)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 539) = 34992 * q + 1154 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 539)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 539) = 17496 * q + 577 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 539)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 539) = 26244 * q + 866 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 539)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 539) = 13122 * q + 433 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 539)).trans (by rw [e12, s12])
  exact e13

theorem d1563 (q : ℕ) : T^[13] (16384 * q + 1563) = 13122 * q + 1253 := by
  have s0 : T (16384 * q + 1563) = 24576 * q + 2345 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 2345) = 36864 * q + 3518 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 3518) = 18432 * q + 1759 := by unfold T; split_ifs <;> omega
  have s3 : T (18432 * q + 1759) = 27648 * q + 2639 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 2639) = 41472 * q + 3959 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 3959) = 62208 * q + 5939 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 5939) = 93312 * q + 8909 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 8909) = 139968 * q + 13364 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 13364) = 69984 * q + 6682 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 6682) = 34992 * q + 3341 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 3341) = 52488 * q + 5012 := by unfold T; split_ifs <;> omega
  have s11 : T (52488 * q + 5012) = 26244 * q + 2506 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 2506) = 13122 * q + 1253 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 1563) = 16384 * q + 1563 := rfl
  have e1 : T^[1] (16384 * q + 1563) = 24576 * q + 2345 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 1563)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 1563) = 36864 * q + 3518 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 1563)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 1563) = 18432 * q + 1759 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 1563)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 1563) = 27648 * q + 2639 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 1563)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 1563) = 41472 * q + 3959 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 1563)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 1563) = 62208 * q + 5939 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 1563)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 1563) = 93312 * q + 8909 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 1563)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 1563) = 139968 * q + 13364 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 1563)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 1563) = 69984 * q + 6682 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 1563)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 1563) = 34992 * q + 3341 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 1563)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 1563) = 52488 * q + 5012 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 1563)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 1563) = 26244 * q + 2506 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 1563)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 1563) = 13122 * q + 1253 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 1563)).trans (by rw [e12, s12])
  exact e13

theorem d2587 (q : ℕ) : T^[12] (16384 * q + 2587) = 8748 * q + 1382 := by
  have s0 : T (16384 * q + 2587) = 24576 * q + 3881 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 3881) = 36864 * q + 5822 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 5822) = 18432 * q + 2911 := by unfold T; split_ifs <;> omega
  have s3 : T (18432 * q + 2911) = 27648 * q + 4367 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 4367) = 41472 * q + 6551 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 6551) = 62208 * q + 9827 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 9827) = 93312 * q + 14741 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 14741) = 139968 * q + 22112 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 22112) = 69984 * q + 11056 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 11056) = 34992 * q + 5528 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 5528) = 17496 * q + 2764 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 2764) = 8748 * q + 1382 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 2587) = 16384 * q + 2587 := rfl
  have e1 : T^[1] (16384 * q + 2587) = 24576 * q + 3881 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 2587)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 2587) = 36864 * q + 5822 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 2587)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 2587) = 18432 * q + 2911 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 2587)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 2587) = 27648 * q + 4367 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 2587)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 2587) = 41472 * q + 6551 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 2587)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 2587) = 62208 * q + 9827 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 2587)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 2587) = 93312 * q + 14741 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 2587)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 2587) = 139968 * q + 22112 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 2587)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 2587) = 69984 * q + 11056 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 2587)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 2587) = 34992 * q + 5528 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 2587)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 2587) = 17496 * q + 2764 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 2587)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 2587) = 8748 * q + 1382 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 2587)).trans (by rw [e11, s11])
  exact e12

theorem d6683 (q : ℕ) : T^[12] (16384 * q + 6683) = 8748 * q + 3569 := by
  have s0 : T (16384 * q + 6683) = 24576 * q + 10025 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 10025) = 36864 * q + 15038 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 15038) = 18432 * q + 7519 := by unfold T; split_ifs <;> omega
  have s3 : T (18432 * q + 7519) = 27648 * q + 11279 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 11279) = 41472 * q + 16919 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 16919) = 62208 * q + 25379 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 25379) = 93312 * q + 38069 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 38069) = 139968 * q + 57104 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 57104) = 69984 * q + 28552 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 28552) = 34992 * q + 14276 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 14276) = 17496 * q + 7138 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 7138) = 8748 * q + 3569 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 6683) = 16384 * q + 6683 := rfl
  have e1 : T^[1] (16384 * q + 6683) = 24576 * q + 10025 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 6683)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 6683) = 36864 * q + 15038 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 6683)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 6683) = 18432 * q + 7519 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 6683)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 6683) = 27648 * q + 11279 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 6683)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 6683) = 41472 * q + 16919 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 6683)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 6683) = 62208 * q + 25379 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 6683)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 6683) = 93312 * q + 38069 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 6683)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 6683) = 139968 * q + 57104 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 6683)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 6683) = 69984 * q + 28552 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 6683)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 6683) = 34992 * q + 14276 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 6683)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 6683) = 17496 * q + 7138 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 6683)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 6683) = 8748 * q + 3569 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 6683)).trans (by rw [e11, s11])
  exact e12

theorem d8731 (q : ℕ) : T^[13] (16384 * q + 8731) = 13122 * q + 6994 := by
  have s0 : T (16384 * q + 8731) = 24576 * q + 13097 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 13097) = 36864 * q + 19646 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 19646) = 18432 * q + 9823 := by unfold T; split_ifs <;> omega
  have s3 : T (18432 * q + 9823) = 27648 * q + 14735 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 14735) = 41472 * q + 22103 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 22103) = 62208 * q + 33155 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 33155) = 93312 * q + 49733 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 49733) = 139968 * q + 74600 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 74600) = 69984 * q + 37300 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 37300) = 34992 * q + 18650 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 18650) = 17496 * q + 9325 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 9325) = 26244 * q + 13988 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 13988) = 13122 * q + 6994 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 8731) = 16384 * q + 8731 := rfl
  have e1 : T^[1] (16384 * q + 8731) = 24576 * q + 13097 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 8731)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 8731) = 36864 * q + 19646 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 8731)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 8731) = 18432 * q + 9823 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 8731)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 8731) = 27648 * q + 14735 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 8731)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 8731) = 41472 * q + 22103 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 8731)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 8731) = 62208 * q + 33155 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 8731)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 8731) = 93312 * q + 49733 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 8731)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 8731) = 139968 * q + 74600 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 8731)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 8731) = 69984 * q + 37300 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 8731)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 8731) = 34992 * q + 18650 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 8731)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 8731) = 17496 * q + 9325 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 8731)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 8731) = 26244 * q + 13988 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 8731)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 8731) = 13122 * q + 6994 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 8731)).trans (by rw [e12, s12])
  exact e13

theorem d9755 (q : ℕ) : T^[13] (16384 * q + 9755) = 13122 * q + 7814 := by
  have s0 : T (16384 * q + 9755) = 24576 * q + 14633 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 14633) = 36864 * q + 21950 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 21950) = 18432 * q + 10975 := by unfold T; split_ifs <;> omega
  have s3 : T (18432 * q + 10975) = 27648 * q + 16463 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 16463) = 41472 * q + 24695 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 24695) = 62208 * q + 37043 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 37043) = 93312 * q + 55565 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 55565) = 139968 * q + 83348 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 83348) = 69984 * q + 41674 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 41674) = 34992 * q + 20837 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 20837) = 52488 * q + 31256 := by unfold T; split_ifs <;> omega
  have s11 : T (52488 * q + 31256) = 26244 * q + 15628 := by unfold T; split_ifs <;> omega
  have s12 : T (26244 * q + 15628) = 13122 * q + 7814 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 9755) = 16384 * q + 9755 := rfl
  have e1 : T^[1] (16384 * q + 9755) = 24576 * q + 14633 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 9755)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 9755) = 36864 * q + 21950 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 9755)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 9755) = 18432 * q + 10975 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 9755)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 9755) = 27648 * q + 16463 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 9755)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 9755) = 41472 * q + 24695 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 9755)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 9755) = 62208 * q + 37043 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 9755)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 9755) = 93312 * q + 55565 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 9755)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 9755) = 139968 * q + 83348 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 9755)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 9755) = 69984 * q + 41674 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 9755)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 9755) = 34992 * q + 20837 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 9755)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 9755) = 52488 * q + 31256 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 9755)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 9755) = 26244 * q + 15628 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 9755)).trans (by rw [e11, s11])
  have e13 : T^[13] (16384 * q + 9755) = 13122 * q + 7814 :=
    (Function.iterate_succ_apply' T 12 (16384 * q + 9755)).trans (by rw [e12, s12])
  exact e13

theorem d10779 (q : ℕ) : T^[12] (16384 * q + 10779) = 8748 * q + 5756 := by
  have s0 : T (16384 * q + 10779) = 24576 * q + 16169 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 16169) = 36864 * q + 24254 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 24254) = 18432 * q + 12127 := by unfold T; split_ifs <;> omega
  have s3 : T (18432 * q + 12127) = 27648 * q + 18191 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 18191) = 41472 * q + 27287 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 27287) = 62208 * q + 40931 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 40931) = 93312 * q + 61397 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 61397) = 139968 * q + 92096 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 92096) = 69984 * q + 46048 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 46048) = 34992 * q + 23024 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 23024) = 17496 * q + 11512 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 11512) = 8748 * q + 5756 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 10779) = 16384 * q + 10779 := rfl
  have e1 : T^[1] (16384 * q + 10779) = 24576 * q + 16169 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 10779)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 10779) = 36864 * q + 24254 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 10779)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 10779) = 18432 * q + 12127 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 10779)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 10779) = 27648 * q + 18191 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 10779)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 10779) = 41472 * q + 27287 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 10779)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 10779) = 62208 * q + 40931 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 10779)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 10779) = 93312 * q + 61397 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 10779)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 10779) = 139968 * q + 92096 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 10779)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 10779) = 69984 * q + 46048 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 10779)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 10779) = 34992 * q + 23024 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 10779)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 10779) = 17496 * q + 11512 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 10779)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 10779) = 8748 * q + 5756 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 10779)).trans (by rw [e11, s11])
  exact e12

theorem d14875 (q : ℕ) : T^[12] (16384 * q + 14875) = 8748 * q + 7943 := by
  have s0 : T (16384 * q + 14875) = 24576 * q + 22313 := by unfold T; split_ifs <;> omega
  have s1 : T (24576 * q + 22313) = 36864 * q + 33470 := by unfold T; split_ifs <;> omega
  have s2 : T (36864 * q + 33470) = 18432 * q + 16735 := by unfold T; split_ifs <;> omega
  have s3 : T (18432 * q + 16735) = 27648 * q + 25103 := by unfold T; split_ifs <;> omega
  have s4 : T (27648 * q + 25103) = 41472 * q + 37655 := by unfold T; split_ifs <;> omega
  have s5 : T (41472 * q + 37655) = 62208 * q + 56483 := by unfold T; split_ifs <;> omega
  have s6 : T (62208 * q + 56483) = 93312 * q + 84725 := by unfold T; split_ifs <;> omega
  have s7 : T (93312 * q + 84725) = 139968 * q + 127088 := by unfold T; split_ifs <;> omega
  have s8 : T (139968 * q + 127088) = 69984 * q + 63544 := by unfold T; split_ifs <;> omega
  have s9 : T (69984 * q + 63544) = 34992 * q + 31772 := by unfold T; split_ifs <;> omega
  have s10 : T (34992 * q + 31772) = 17496 * q + 15886 := by unfold T; split_ifs <;> omega
  have s11 : T (17496 * q + 15886) = 8748 * q + 7943 := by unfold T; split_ifs <;> omega
  have e0 : T^[0] (16384 * q + 14875) = 16384 * q + 14875 := rfl
  have e1 : T^[1] (16384 * q + 14875) = 24576 * q + 22313 :=
    (Function.iterate_succ_apply' T 0 (16384 * q + 14875)).trans (by rw [e0, s0])
  have e2 : T^[2] (16384 * q + 14875) = 36864 * q + 33470 :=
    (Function.iterate_succ_apply' T 1 (16384 * q + 14875)).trans (by rw [e1, s1])
  have e3 : T^[3] (16384 * q + 14875) = 18432 * q + 16735 :=
    (Function.iterate_succ_apply' T 2 (16384 * q + 14875)).trans (by rw [e2, s2])
  have e4 : T^[4] (16384 * q + 14875) = 27648 * q + 25103 :=
    (Function.iterate_succ_apply' T 3 (16384 * q + 14875)).trans (by rw [e3, s3])
  have e5 : T^[5] (16384 * q + 14875) = 41472 * q + 37655 :=
    (Function.iterate_succ_apply' T 4 (16384 * q + 14875)).trans (by rw [e4, s4])
  have e6 : T^[6] (16384 * q + 14875) = 62208 * q + 56483 :=
    (Function.iterate_succ_apply' T 5 (16384 * q + 14875)).trans (by rw [e5, s5])
  have e7 : T^[7] (16384 * q + 14875) = 93312 * q + 84725 :=
    (Function.iterate_succ_apply' T 6 (16384 * q + 14875)).trans (by rw [e6, s6])
  have e8 : T^[8] (16384 * q + 14875) = 139968 * q + 127088 :=
    (Function.iterate_succ_apply' T 7 (16384 * q + 14875)).trans (by rw [e7, s7])
  have e9 : T^[9] (16384 * q + 14875) = 69984 * q + 63544 :=
    (Function.iterate_succ_apply' T 8 (16384 * q + 14875)).trans (by rw [e8, s8])
  have e10 : T^[10] (16384 * q + 14875) = 34992 * q + 31772 :=
    (Function.iterate_succ_apply' T 9 (16384 * q + 14875)).trans (by rw [e9, s9])
  have e11 : T^[11] (16384 * q + 14875) = 17496 * q + 15886 :=
    (Function.iterate_succ_apply' T 10 (16384 * q + 14875)).trans (by rw [e10, s10])
  have e12 : T^[12] (16384 * q + 14875) = 8748 * q + 7943 :=
    (Function.iterate_succ_apply' T 11 (16384 * q + 14875)).trans (by rw [e11, s11])
  exact e12

end E1135c

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n hn hmem
  change ∃ k : ℕ, E1135c.T^[k] n < n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hq : n = 16384 * (n / 16384) + n % 16384 := by omega
  rcases hmem with h | h | h | h | h | h | h | h
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135c.d539]
    omega
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135c.d1563]
    omega
  · rw [h] at hq
    refine ⟨12, ?_⟩
    rw [hq, E1135c.d2587]
    omega
  · rw [h] at hq
    refine ⟨12, ?_⟩
    rw [hq, E1135c.d6683]
    omega
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135c.d8731]
    omega
  · rw [h] at hq
    refine ⟨13, ?_⟩
    rw [hq, E1135c.d9755]
    omega
  · rw [h] at hq
    refine ⟨12, ?_⟩
    rw [hq, E1135c.d10779]
    omega
  · rw [h] at hq
    refine ⟨12, ?_⟩
    rw [hq, E1135c.d14875]
    omega

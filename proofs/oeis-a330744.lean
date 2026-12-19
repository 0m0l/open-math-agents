import OMAStatements.S_oeis_a330744
import Mathlib

open OMA.S_oeis_a330744

namespace OMA.P_oeis_a330744

theorem tau_pos (es : List Nat) : 0 < tau es := by
  induction es with
  | nil => decide
  | cons e es ih =>
    exact Nat.mul_pos (Nat.succ_pos e) ih

theorem double_gt (es : List Nat) : tau es < tau (doubleShape es) := by
  cases es with
  | nil => decide
  | cons e es =>
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (e+1)) (tau_pos es)

theorem fold_tau (target : Nat) (xs : List Entry) (best : Entry)
    (h : tau best.2 = target) :
    tau (xs.foldl (fun best v =>
      if v.1 < best.1 && tau v.2 == target then v else best) best).2 = target := by
  induction xs generalizing best with
  | nil => exact h
  | cons v vs ih =>
    rw [List.foldl_cons]
    apply ih
    split
    next hv => simp_all
    next => exact h

theorem next_tau (x : Entry) : tau (next x).2 = tau (doubleShape x.2) := by
  unfold next
  apply fold_tau
  rfl

theorem increasing : StrictMono (fun i => tau (right i).2) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change tau (right i).2 < tau (next (right i)).2
  rw [next_tau]
  exact double_gt (right i).2

theorem r0 : right 0 = (1, []) := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r1 : right 1 = (2, [1]) := by rw [right, r0]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r2 : right 2 = (4, [2]) := by rw [right, r1]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r3 : right 3 = (6, [1, 1]) := by rw [right, r2]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r4 : right 4 = (12, [2, 1]) := by rw [right, r3]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r5 : right 5 = (24, [3, 1]) := by rw [right, r4]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r6 : right 6 = (48, [4, 1]) := by rw [right, r5]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r7 : right 7 = (60, [2, 1, 1]) := by rw [right, r6]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r8 : right 8 = (120, [3, 1, 1]) := by rw [right, r7]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r9 : right 9 = (240, [4, 1, 1]) := by rw [right, r8]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r10 : right 10 = (360, [3, 2, 1]) := by rw [right, r9]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r11 : right 11 = (720, [4, 2, 1]) := by rw [right, r10]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r12 : right 12 = (1260, [2, 2, 1, 1]) := by rw [right, r11]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r13 : right 13 = (2520, [3, 2, 1, 1]) := by rw [right, r12]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r14 : right 14 = (5040, [4, 2, 1, 1]) := by rw [right, r13]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r15 : right 15 = (10080, [5, 2, 1, 1]) := by rw [right, r14]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r16 : right 16 = (20160, [6, 2, 1, 1]) := by rw [right, r15]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r17 : right 17 = (27720, [3, 2, 1, 1, 1]) := by rw [right, r16]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r18 : right 18 = (55440, [4, 2, 1, 1, 1]) := by rw [right, r17]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r19 : right 19 = (110880, [5, 2, 1, 1, 1]) := by rw [right, r18]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r20 : right 20 = (221760, [6, 2, 1, 1, 1]) := by rw [right, r19]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r21 : right 21 = (332640, [5, 3, 1, 1, 1]) := by rw [right, r20]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r22 : right 22 = (665280, [6, 3, 1, 1, 1]) := by rw [right, r21]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r23 : right 23 = (1081080, [3, 3, 1, 1, 1, 1]) := by rw [right, r22]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r24 : right 24 = (2162160, [4, 3, 1, 1, 1, 1]) := by rw [right, r23]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r25 : right 25 = (4324320, [5, 3, 1, 1, 1, 1]) := by rw [right, r24]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r26 : right 26 = (8648640, [6, 3, 1, 1, 1, 1]) := by rw [right, r25]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r27 : right 27 = (17297280, [7, 3, 1, 1, 1, 1]) := by rw [right, r26]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r28 : right 28 = (21621600, [5, 3, 2, 1, 1, 1]) := by rw [right, r27]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r29 : right 29 = (43243200, [6, 3, 2, 1, 1, 1]) := by rw [right, r28]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r30 : right 30 = (73513440, [5, 3, 1, 1, 1, 1, 1]) := by rw [right, r29]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r31 : right 31 = (147026880, [6, 3, 1, 1, 1, 1, 1]) := by rw [right, r30]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r32 : right 32 = (294053760, [7, 3, 1, 1, 1, 1, 1]) := by rw [right, r31]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r33 : right 33 = (367567200, [5, 3, 2, 1, 1, 1, 1]) := by rw [right, r32]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r34 : right 34 = (735134400, [6, 3, 2, 1, 1, 1, 1]) := by rw [right, r33]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r35 : right 35 = (1396755360, [5, 3, 1, 1, 1, 1, 1, 1]) := by rw [right, r34]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r36 : right 36 = (2793510720, [6, 3, 1, 1, 1, 1, 1, 1]) := by rw [right, r35]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r37 : right 37 = (5587021440, [7, 3, 1, 1, 1, 1, 1, 1]) := by rw [right, r36]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r38 : right 38 = (6983776800, [5, 3, 2, 1, 1, 1, 1, 1]) := by rw [right, r37]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r39 : right 39 = (13967553600, [6, 3, 2, 1, 1, 1, 1, 1]) := by rw [right, r38]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r40 : right 40 = (27935107200, [7, 3, 2, 1, 1, 1, 1, 1]) := by rw [right, r39]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r41 : right 41 = (48886437600, [5, 3, 2, 2, 1, 1, 1, 1]) := by rw [right, r40]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r42 : right 42 = (97772875200, [6, 3, 2, 2, 1, 1, 1, 1]) := by rw [right, r41]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r43 : right 43 = (160626866400, [5, 3, 2, 1, 1, 1, 1, 1, 1]) := by rw [right, r42]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r44 : right 44 = (321253732800, [6, 3, 2, 1, 1, 1, 1, 1, 1]) := by rw [right, r43]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r45 : right 45 = (642507465600, [7, 3, 2, 1, 1, 1, 1, 1, 1]) := by rw [right, r44]; decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem r46 : right 46 = (1124388064800, [5, 3, 2, 2, 1, 1, 1, 1, 1]) := by rw [right, r45]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem left_has : [7, 4, 2, 1, 1, 1, 1, 1, 1] ∈ leftPrefix 1927522396800 := by
  decide

end OMA.P_oeis_a330744

open OMA.P_oeis_a330744

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330744.main) := by
  intro h
  obtain ⟨len, hl⟩ := h 1927522396800
  have hm := hl.subset left_has
  obtain ⟨i, hi, heq⟩ := List.mem_map.mp hm
  have ht : tau (right i).2 = 7680 := by rw [heq]; decide
  by_cases hle : i ≤ 46
  · have hb := increasing.monotone hle
    rw [r46] at hb
    change tau (right i).2 ≤ 6912 at hb
    omega
  · have hge : 47 ≤ i := by omega
    have hb := increasing.monotone hge
    change tau (next (right 46)).2 ≤ tau (right i).2 at hb
    rw [next_tau, r46] at hb
    change 8064 ≤ tau (right i).2 at hb
    omega

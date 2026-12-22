import OMAReductions.R_oeis_a293011_R1

/- The finite step of OEIS A293011. Following the sparse binary search
suggested in the parent reduction, the table gives at most two occupied
bit positions for each multiplier. Repeated positions represent one bit. -/

private def digitSum (base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => n % base + digitSum base fuel (n / base)

private theorem digitSum_zero (base fuel : ℕ) : digitSum base fuel 0 = 0 := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp [digitSum, ih]

private theorem digitSum_correct {base : ℕ} (hb : 1 < base) (fuel n : ℕ)
    (hn : n < base ^ fuel) : digitSum base fuel n = (Nat.digits base n).sum := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [h, digitSum]
  | succ fuel ih =>
    by_cases h : n = 0
    · simp [h, digitSum_zero]
    · rw [Nat.digits_eq_cons_digits_div hb h, List.sum_cons, digitSum,
          ih (n / base) ((Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [pow_succ] using hn))]

private def bitPositions : Array (ℕ × ℕ) := #[
  (0, 0), (1, 1), (2, 1), (2, 2), (5, 5), (5, 4), (4, 4),
  (3, 3), (8, 5), (6, 6), (7, 7), (13, 2), (8, 8), (11, 11),
  (14, 9), (18, 14), (21, 9), (19, 16), (12, 12), (13, 13), (23, 0),
  (14, 14), (29, 5), (28, 5), (16, 16), (15, 15), (28, 19), (34, 8),
  (19, 19), (32, 1), (20, 20), (33, 1), (33, 2), (36, 8), (27, 27),
  (33, 12), (24, 24), (43, 19), (42, 41), (26, 26), (23, 23), (45, 38),
  (28, 28), (49, 41), (48, 45), (42, 42), (31, 31), (49, 20), (62, 26),
  (41, 41), (53, 46), (62, 54), (59, 43), (60, 45), (66, 0), (37, 37),
  (65, 36), (32, 32), (35, 35), (65, 28), (34, 34), (33, 33), (68, 29),
  (36, 36), (49, 49), (74, 1), (38, 38), (47, 47), (82, 17), (46, 46),
  (39, 39), (74, 53), (48, 48), (61, 61), (94, 3), (50, 50), (53, 53),
  (93, 74), (52, 52), (51, 51), (97, 94), (54, 54), (111, 23), (104, 61),
  (56, 56), (65, 65), (105, 68), (64, 64), (63, 63), (111, 78), (116, 28),
  (55, 55), (112, 81), (116, 62), (119, 35), (113, 112), (120, 44), (119, 61),
  (115, 76), (78, 78), (119, 39), (115, 80), (68, 68), (77, 77), (119, 46),
  (76, 76), (81, 81), (133, 112), (66, 66), (67, 67), (137, 132), (80, 80),
  (89, 89), (139, 60), (88, 88), (139, 83), (140, 83), (84, 84), (109, 109),
  (142, 33), (104, 104), (83, 83), (151, 36), (82, 82), (75, 75), (139, 82),
  (96, 96), (85, 85), (152, 37), (74, 74), (165, 19), (162, 157), (158, 138),
  (165, 27), (165, 66), (170, 88), (97, 97), (167, 156), (92, 92), (95, 95),
  (170, 105), (106, 106), (111, 111), (167, 158), (108, 108), (91, 91), (178, 21),
  (122, 122), (183, 97), (185, 10), (94, 94), (117, 117), (185, 2), (186, 72),
  (127, 127), (185, 6), (198, 118), (113, 113), (202, 149), (112, 112), (213, 9),
  (208, 205), (210, 174), (115, 115), (201, 148), (116, 116), (119, 119), (213, 14),
  (118, 118), (123, 123), (215, 206), (120, 120), (121, 121), (220, 3), (214, 126),
  (137, 137), (220, 17), (124, 124), (237, 213), (220, 13), (132, 132), (225, 221),
  (220, 117), (134, 134), (143, 143), (220, 95), (220, 106), (129, 129), (222, 81),
  (138, 138), (133, 133), (240, 59), (146, 146), (249, 145), (241, 90), (130, 130),
  (243, 219), (249, 186), (162, 162), (255, 215)]

private def witness (i : ℕ) : ℕ :=
  let (a, b) := bitPositions[i]!
  if a = b then 2 ^ a else 2 ^ a + 2 ^ b

private def checkRow (i : ℕ) : Bool :=
  let k := witness i
  decide (0 < k ∧ k < 10 ^ 77 ∧ k < 2 ^ 256 ∧
    digitSum 10 77 k = (i + 1) * digitSum 2 256 k)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4500000 in
private theorem table_correct : (List.range 200).all checkRow = true := by
  decide +kernel

set_option maxRecDepth 24000 in
theorem OMA.solution : OMA.R_oeis_a293011_R1.H1 := by
  intro n hn hle
  have h := List.all_eq_true.mp table_correct (n-1) (List.mem_range.mpr (by omega))
  unfold checkRow at h
  obtain ⟨pos, dec, bin, eq⟩ := of_decide_eq_true h
  let k := witness (n-1)
  have hd := digitSum_correct (by decide : 1 < 10) 77 k dec
  have hb := digitSum_correct (by decide : 1 < 2) 256 k bin
  have hi : n - 1 + 1 = n := by omega
  refine ⟨k, pos, hd.symm.trans (eq.trans ?_)⟩
  exact (congrArg (fun m => m * digitSum 2 256 k) hi).trans (congrArg (n * ·) hb)

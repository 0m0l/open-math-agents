import OMAReductions.R_oeis_a341860_R1

-- Credit: @longvvy

/-! Prime-power certificates for the first 196 Carmichael quotients. -/

open ArithmeticFunction

private def modulus : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e, _) :: tail => p ^ e * modulus tail

private def primePowerExponent (p e : ℕ) : ℕ :=
  if p = 2 then
    if e = 2 then 2 else 2 ^ (e - 2)
  else p ^ (e - 1) * (p - 1)

private def exponent : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e, _) :: tail => Nat.lcm (primePowerExponent p e) (exponent tail)

private def trial (p bound : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < (bound + 1) * (bound + 1)) &&
    (List.range' 2 (bound - 1)).all (fun d => decide (p % d ≠ 0))

private theorem trial_prime {p bound : ℕ} (h : trial p bound = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, fun d hd hdp divides => ?_⟩
  have hbound := Nat.sqrt_lt.mpr h.1.2
  have hmem : d ∈ List.range' 2 (bound - 1) := by
    rw [List.mem_range']
    exact ⟨d - 2, by omega, by omega⟩
  have hmod := List.all_eq_true.mp h.2 d hmem
  exact (of_decide_eq_true hmod) (Nat.mod_eq_zero_of_dvd divides)

private def valid : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (p, e, bound) :: tail =>
      (trial p bound && decide (0 < e ∧ (p ^ e).gcd (modulus tail) = 1)) && valid tail

private theorem primePower_correct {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    carmichael (p ^ e) = primePowerExponent p e := by
  by_cases h : p = 2
  · subst p
    by_cases h₂ : e = 2
    · subst e
      rw [carmichael_two_pow_of_le_two (by decide : 2 ≤ 2)]
      rfl
    · simp [primePowerExponent, h₂, carmichael_two_pow_of_ne_two h₂]
  · rw [carmichael_pow_of_prime_ne_two e hp h, Nat.totient_prime_pow hp he]
    simp [primePowerExponent, h]

private theorem exponent_correct (factors : List (ℕ × ℕ × ℕ)) (h : valid factors = true) :
    carmichael (modulus factors) = exponent factors := by
  induction factors with
  | nil =>
    simpa [modulus, exponent] using (carmichael_two_pow_of_le_two (by decide : 0 ≤ 2))
  | cons head tail ih =>
    obtain ⟨p, e, bound⟩ := head
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, he, hc⟩, ht⟩ := h
    have hPrime := trial_prime hp
    have hCoprime : (p ^ e).Coprime (modulus tail) := hc
    simp only [modulus, exponent, carmichael_mul hCoprime, primePower_correct hPrime he, ih ht]

private abbrev Row := ℕ × ℕ × List (ℕ × ℕ × ℕ)

private def check (row : Row) : Bool :=
  valid row.2.2 &&
    decide (0 < row.2.1 ∧ modulus row.2.2 = row.2.1 ^ 2 ∧
      exponent row.2.2 = row.1 * row.2.1)


private def pSq (p b : ℕ) : ℕ × ℕ × ℕ := (p, 2, b)
private def four := pSq 2 1
private def sixteen : ℕ × ℕ × ℕ := (2, 4, 1)

private def rows1 : List Row := [
  (1, 1, []),
  (2, 3, [pSq 3 1]),
  (3, 14, [four, pSq 7 2]),
  (4, 5, [pSq 5 2]),
  (5, 22, [four, pSq 11 3]),
  (6, 7, [pSq 7 2]),
  (7, 116, [sixteen, pSq 29 5]),
  (8, 32, [(2, 10, 1)]),
  (9, 38, [four, pSq 19 4]),
  (10, 11, [pSq 11 3]),
  (11, 46, [four, pSq 23 4]),
  (12, 13, [pSq 13 3]),
  (13, 212, [sixteen, pSq 53 7]),
  (14, 58, [four, pSq 29 5])]

private def rows15 : List Row := [
  (15, 62, [four, pSq 31 5]),
  (16, 17, [pSq 17 4]),
  (17, 618, [four, pSq 3 1, pSq 103 10]),
  (18, 19, [pSq 19 4]),
  (19, 2748, [sixteen, pSq 3 1, pSq 229 15]),
  (20, 25, [(5, 4, 2)]),
  (21, 86, [four, pSq 43 6]),
  (22, 23, [pSq 23 4]),
  (23, 94, [four, pSq 47 6]),
  (24, 219, [pSq 3 1, pSq 73 8]),
  (25, 404, [sixteen, pSq 101 10]),
  (26, 106, [four, pSq 53 7]),
  (27, 162, [four, (3, 8, 1)]),
  (28, 29, [pSq 29 5])]

private def rows29 : List Row := [
  (29, 118, [four, pSq 59 7]),
  (30, 31, [pSq 31 5]),
  (31, 4476, [sixteen, pSq 3 1, pSq 373 19]),
  (32, 128, [(2, 14, 1)]),
  (33, 134, [four, pSq 67 8]),
  (34, 309, [pSq 3 1, pSq 103 10]),
  (35, 142, [four, pSq 71 8]),
  (36, 37, [pSq 37 6]),
  (37, 596, [sixteen, pSq 149 12]),
  (38, 1374, [four, pSq 3 1, pSq 229 15]),
  (39, 158, [four, pSq 79 8]),
  (40, 41, [pSq 41 6]),
  (41, 166, [four, pSq 83 9]),
  (42, 43, [pSq 43 6])]

private def rows43 : List Row := [
  (43, 692, [sixteen, pSq 173 13]),
  (44, 115, [pSq 5 2, pSq 23 4]),
  (45, 418, [four, pSq 11 3, pSq 19 4]),
  (46, 47, [pSq 47 6]),
  (47, 1698, [four, pSq 3 1, pSq 283 16]),
  (48, 119, [pSq 7 2, pSq 17 4]),
  (49, 788, [sixteen, pSq 197 14]),
  (50, 202, [four, pSq 101 10]),
  (51, 206, [four, pSq 103 10]),
  (52, 53, [pSq 53 7]),
  (53, 214, [four, pSq 107 10]),
  (54, 81, [(3, 8, 1)]),
  (55, 242, [four, (11, 4, 3)]),
  (56, 226, [four, pSq 113 10])]

private def rows57 : List Row := [
  (57, 916, [sixteen, pSq 229 15]),
  (58, 59, [pSq 59 7]),
  (59, 8508, [sixteen, pSq 3 1, pSq 709 26]),
  (60, 61, [pSq 61 7]),
  (61, 2202, [four, pSq 3 1, pSq 367 19]),
  (62, 2238, [four, pSq 3 1, pSq 373 19]),
  (63, 254, [four, pSq 127 11]),
  (64, 256, [(2, 16, 1)]),
  (65, 262, [four, pSq 131 11]),
  (66, 67, [pSq 67 8]),
  (67, 1076, [sixteen, pSq 269 16]),
  (68, 274, [four, pSq 137 11]),
  (69, 278, [four, pSq 139 11]),
  (70, 71, [pSq 71 8])]

private def rows71 : List Row := [
  (71, 10236, [sixteen, pSq 3 1, pSq 853 29]),
  (72, 73, [pSq 73 8]),
  (73, 1172, [sixteen, pSq 293 17]),
  (74, 298, [four, pSq 149 12]),
  (75, 302, [four, pSq 151 12]),
  (76, 687, [pSq 3 1, pSq 229 15]),
  (77, 2668, [sixteen, pSq 23 4, pSq 29 5]),
  (78, 79, [pSq 79 8]),
  (79, 1268, [sixteen, pSq 317 17]),
  (80, 187, [pSq 11 3, pSq 17 4]),
  (81, 326, [four, pSq 163 12]),
  (82, 83, [pSq 83 9]),
  (83, 334, [four, pSq 167 12]),
  (84, 215, [pSq 5 2, pSq 43 6])]

private def rows85 : List Row := [
  (85, 6798, [four, pSq 3 1, pSq 11 3, pSq 103 10]),
  (86, 346, [four, pSq 173 13]),
  (87, 826, [four, pSq 7 2, pSq 59 7]),
  (88, 89, [pSq 89 9]),
  (89, 358, [four, pSq 179 13]),
  (90, 209, [pSq 11 3, pSq 19 4]),
  (91, 3282, [four, pSq 3 1, pSq 547 23]),
  (92, 235, [pSq 5 2, pSq 47 6]),
  (93, 1492, [sixteen, pSq 373 19]),
  (94, 849, [pSq 3 1, pSq 283 16]),
  (95, 382, [four, pSq 191 13]),
  (96, 97, [pSq 97 9]),
  (97, 1556, [sixteen, pSq 389 19]),
  (98, 394, [four, pSq 197 14])]

private def rows99 : List Row := [
  (99, 398, [four, pSq 199 14]),
  (100, 101, [pSq 101 10]),
  (101, 3642, [four, pSq 3 1, pSq 607 24]),
  (102, 103, [pSq 103 10]),
  (103, 3714, [four, pSq 3 1, pSq 619 24]),
  (104, 939, [pSq 3 1, pSq 313 17]),
  (105, 422, [four, pSq 211 14]),
  (106, 107, [pSq 107 10]),
  (107, 3858, [four, pSq 3 1, pSq 643 25]),
  (108, 109, [pSq 109 10]),
  (109, 21820, [sixteen, pSq 5 2, pSq 1091 33]),
  (110, 121, [(11, 4, 3)]),
  (111, 446, [four, pSq 223 14]),
  (112, 113, [pSq 113 10])]

private def rows113 : List Row := [
  (113, 454, [four, pSq 227 15]),
  (114, 458, [four, pSq 229 15]),
  (115, 1034, [four, pSq 11 3, pSq 47 6]),
  (116, 295, [pSq 5 2, pSq 59 7]),
  (117, 3002, [four, pSq 19 4, pSq 79 8]),
  (118, 4254, [four, pSq 3 1, pSq 709 26]),
  (119, 478, [four, pSq 239 15]),
  (120, 287, [pSq 7 2, pSq 41 6]),
  (121, 4362, [four, pSq 3 1, pSq 727 26]),
  (122, 1101, [pSq 3 1, pSq 367 19]),
  (123, 1162, [four, pSq 7 2, pSq 83 9]),
  (124, 1119, [pSq 3 1, pSq 373 19]),
  (125, 502, [four, pSq 251 15]),
  (126, 127, [pSq 127 11])]

private def rows127 : List Row := [
  (127, 2036, [sixteen, pSq 509 22]),
  (128, 512, [(2, 18, 1)]),
  (129, 4844, [sixteen, pSq 7 2, pSq 173 13]),
  (130, 131, [pSq 131 11]),
  (131, 526, [four, pSq 263 16]),
  (132, 299, [pSq 13 3, pSq 23 4]),
  (133, 19164, [sixteen, pSq 3 1, pSq 1597 39]),
  (134, 538, [four, pSq 269 16]),
  (135, 542, [four, pSq 271 16]),
  (136, 137, [pSq 137 11]),
  (137, 4938, [four, pSq 3 1, pSq 823 28]),
  (138, 139, [pSq 139 11]),
  (139, 2228, [sixteen, pSq 557 23]),
  (140, 319, [pSq 11 3, pSq 29 5])]

private def rows141 : List Row := [
  (141, 566, [four, pSq 283 16]),
  (142, 2276, [sixteen, pSq 569 23]),
  (143, 4876, [sixteen, pSq 23 4, pSq 53 7]),
  (144, 323, [pSq 17 4, pSq 19 4]),
  (145, 1298, [four, pSq 11 3, pSq 59 7]),
  (146, 586, [four, pSq 293 17]),
  (147, 686, [four, (7, 6, 2)]),
  (148, 149, [pSq 149 12]),
  (149, 21468, [sixteen, pSq 3 1, pSq 1789 42]),
  (150, 151, [pSq 151 12]),
  (151, 5442, [four, pSq 3 1, pSq 907 30]),
  (152, 1371, [pSq 3 1, pSq 457 21]),
  (153, 614, [four, pSq 307 17]),
  (154, 1334, [four, pSq 23 4, pSq 29 5])]

private def rows155 : List Row := [
  (155, 622, [four, pSq 311 17]),
  (156, 157, [pSq 157 12]),
  (157, 31420, [sixteen, pSq 5 2, pSq 1571 39]),
  (158, 634, [four, pSq 317 17]),
  (159, 1498, [four, pSq 7 2, pSq 107 10]),
  (160, 1408, [(2, 14, 1), pSq 11 3]),
  (161, 5452, [sixteen, pSq 29 5, pSq 47 6]),
  (162, 163, [pSq 163 12]),
  (163, 2612, [sixteen, pSq 653 25]),
  (164, 415, [pSq 5 2, pSq 83 9]),
  (165, 662, [four, pSq 331 18]),
  (166, 167, [pSq 167 12]),
  (167, 98238, [four, pSq 3 1, pSq 7 2, pSq 2339 48]),
  (168, 674, [four, pSq 337 18])]

private def rows169 : List Row := [
  (169, 2708, [sixteen, pSq 677 26]),
  (170, 3399, [pSq 3 1, pSq 11 3, pSq 103 10]),
  (171, 722, [four, (19, 4, 4)]),
  (172, 173, [pSq 173 13]),
  (173, 694, [four, pSq 347 18]),
  (174, 413, [pSq 7 2, pSq 59 7]),
  (175, 2804, [sixteen, pSq 701 26]),
  (176, 391, [pSq 17 4, pSq 23 4]),
  (177, 2836, [sixteen, pSq 709 26]),
  (178, 179, [pSq 179 13]),
  (179, 718, [four, pSq 359 18]),
  (180, 181, [pSq 181 13]),
  (181, 6522, [four, pSq 3 1, pSq 1087 32]),
  (182, 1641, [pSq 3 1, pSq 547 23])]

private def rows183 : List Row := [
  (183, 734, [four, pSq 367 19]),
  (184, 1504, [(2, 10, 1), pSq 47 6]),
  (185, 6556, [sixteen, pSq 11 3, pSq 149 12]),
  (186, 746, [four, pSq 373 19]),
  (187, 6738, [four, pSq 3 1, pSq 1123 33]),
  (188, 4245, [pSq 3 1, pSq 5 2, pSq 283 16]),
  (189, 758, [four, pSq 379 19]),
  (190, 191, [pSq 191 13]),
  (191, 766, [four, pSq 383 19]),
  (192, 193, [pSq 193 13]),
  (193, 3092, [sixteen, pSq 773 27]),
  (194, 778, [four, pSq 389 19]),
  (195, 1738, [four, pSq 11 3, pSq 79 8]),
  (196, 197, [pSq 197 14])]

private def rows : List Row :=
  rows1 ++ rows15 ++ rows29 ++ rows43 ++ rows57 ++ rows71 ++ rows85 ++ rows99 ++ rows113 ++ rows127 ++ rows141 ++ rows155 ++ rows169 ++ rows183

set_option maxRecDepth 4096 in
private theorem rows_checked : rows.all check = true := by
  simp only [rows, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals rfl

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a341860_R1.H1 := by
  intro n hn hbound
  have covered : rows.map Prod.fst = List.range' 1 196 := rfl
  have member : n ∈ rows.map Prod.fst := by
    rw [covered, List.mem_range']
    exact ⟨n - 1, by omega, by omega⟩
  obtain ⟨⟨m, k, factors⟩, hm, rfl⟩ := List.mem_map.mp member
  have hc := List.all_eq_true.mp rows_checked _ hm
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hvalid, hpos, hproduct, hexponent⟩ := hc
  exact ⟨k, hpos, by rw [← hproduct, exponent_correct factors hvalid, hexponent]⟩

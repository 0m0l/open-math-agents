import OMAReductions.R_oeis_a284025_R1

open OMA.S_oeis_a284025 Finset PowerSeries

-- The certificate stores one quadrant per generation. Bit x of row y gives cell (x, y).
-- grid looks up the reflected coordinates and transition checks all four quadrants.
private def rows : Array (Array ℕ) := #[
  #[1],
  #[3, 1],
  #[7, 1, 1],
  #[13, 4, 3, 1],
  #[25, 4, 2, 1, 1],
  #[59, 21, 2, 1, 3, 1],
  #[127, 23, 19, 1, 7, 1, 1],
  #[215, 67, 57, 20, 13, 4, 3, 1],
  #[407, 73, 41, 30, 9, 4, 2, 1, 1],
  #[957, 328, 33, 27, 9, 5, 2, 1, 3, 1],
  #[2029, 328, 289, 19, 8, 5, 3, 1, 7, 1,
    1],
  #[3429, 1112, 937, 278, 10, 5, 3, 4, 13, 4,
    3, 1],
  #[6437, 1136, 697, 284, 270, 7, 2, 4, 25, 4,
    2, 1, 1],
  #[15245, 5476, 659, 265, 900, 258, 2, 21, 59, 21,
    2, 1, 3, 1],
  #[32665, 6116, 5010, 265, 1989, 258, 274, 23, 127, 23,
    19, 1, 7, 1, 1],
  #[55067, 17317, 14610, 5193, 3429, 1106, 952, 322, 215, 67,
    57, 20, 13, 4, 3, 1],
  #[103967, 18855, 10579, 7881, 2341, 1138, 748, 458, 150, 73,
    41, 30, 9, 4, 2, 1, 1],
  #[245271, 84131, 8657, 7048, 2341, 1330, 580, 398, 188, 73,
    33, 27, 9, 5, 2, 1, 3, 1],
  #[518935, 84641, 73937, 4904, 2149, 1434, 596, 294, 169, 75,
    32, 19, 8, 5, 3, 1, 7, 1, 1],
  #[876821, 285348, 239731, 71464, 2629, 1422, 596, 290, 169, 90,
    40, 22, 10, 5, 3, 4, 13, 4, 3, 1],
  #[1646865, 291500, 178546, 73130, 69189, 1934, 596, 298, 173, 114,
    56, 28, 14, 7, 2, 4, 25, 4, 2, 1,
    1],
  #[3899667, 1402813, 168434, 67818, 230471, 66190, 604, 302, 135, 98,
    18, 8, 4, 2, 2, 21, 59, 21, 2, 1,
    3, 1],
  #[8355843, 1568023, 1283234, 67656, 508994, 66180, 67160, 292, 130, 96,
    86, 10, 4, 2, 18, 23, 127, 23, 19, 1,
    7, 1, 1],
  #[14090241, 4434198, 3743402, 1329244, 877674, 279188, 232536, 66852, 130, 36,
    212, 78, 4, 18, 56, 66, 215, 67, 57, 20,
    13, 4, 3, 1],
  #[26607617, 4827412, 2710206, 2017916, 603198, 281244, 170312, 66852, 66754, 44,
    400, 110, 84, 18, 44, 74, 406, 73, 41, 30,
    9, 4, 2, 1, 1],
  #[62783491, 21540117, 2216598, 1805176, 605342, 346760, 176456, 70964, 233162, 66860,
    914, 314, 212, 82, 36, 334, 956, 329, 33, 27,
    9, 5, 2, 1, 3, 1],
  #[132841475, 21671223, 18928514, 1255888, 535690, 346754, 238920, 70972, 511950, 67364,
    66514, 314, 132, 90, 292, 326, 2025, 331, 288, 19,
    8, 5, 3, 1, 7, 1, 1],
  #[224460801, 73051510, 61371170, 18294992, 664586, 351878, 238922, 282664, 879942, 279076,
    229746, 65834, 164, 350, 932, 1090, 3433, 1114, 936, 278,
    10, 5, 3, 4, 13, 4, 3, 1],
  #[421593089, 74624340, 45707810, 18713296, 17704010, 489092, 189786, 290856, 1649986, 281132,
    164210, 66314, 65700, 502, 740, 1098, 6445, 1138, 696, 284,
    270, 7, 2, 4, 25, 4, 2, 1, 1],
  #[998309891, 359116117, 43111074, 17336976, 59024490, 16986772, 183634, 1388588, 3908930, 1399340,
    166226, 67146, 230052, 65970, 580, 5470, 15271, 5474, 658, 264,
    900, 258, 2, 21, 59, 21, 2, 1, 3, 1],
  #[2139095043, 401419607, 328520354, 17312400, 130327674, 16847508, 18074962, 1511468, 8365378, 1561132,
    1280338, 66634, 508580, 65818, 70212, 5972, 32738, 6080, 5014, 266,
    1988, 258, 274, 23, 127, 23, 19, 1, 7, 1,
    1],
  #[3607101441, 1135160662, 958329506, 340273808, 224830554, 72700548, 62483794, 21123116, 14101826, 4444716,
    3737938, 1328458, 877220, 282974, 244452, 82452, 55138, 17300, 14644, 5198,
    3428, 1106, 952, 322, 215, 67, 57, 20, 13, 4,
    3, 1],
  #[6811549697, 1235823956, 693809826, 516426384, 153265226, 74805892, 48840018, 30076972, 9846082, 4805164,
    2689362, 2016586, 599012, 291318, 191136, 116884, 38498, 18836, 10528, 7886,
    2340, 1138, 748, 458, 150, 73, 41, 30, 9, 4,
    2, 1, 1],
]

private def grid (t : ℕ) (x y : ℤ) : Bool :=
  if -(t : ℤ) ≤ x ∧ x ≤ t ∧ -(t : ℤ) ≤ y ∧ y ≤ t then
    ((rows[t]?.getD #[])[y.natAbs]?.getD 0).testBit x.natAbs
  else false

private def step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (782 : ℕ).testBit ((f x y).toNat + 2 * ((f (x + 1) y).toNat + (f (x - 1) y).toNat +
    (f x (y + 1)).toNat + (f x (y - 1)).toNat))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem transition (t : ℕ) (ht : t < 32) :
    ∀ i j : Fin (2 * (t + 1) + 1),
      grid (t + 1) ((i : ℕ) - ((t : ℤ) + 1)) ((j : ℕ) - ((t : ℤ) + 1)) =
        step (grid t) ((i : ℕ) - ((t : ℤ) + 1)) ((j : ℕ) - ((t : ℤ) + 1)) := by
  interval_cases t <;> decide +kernel

private theorem gridCorrect (t : ℕ) (ht : t ≤ 32) (x y : ℤ) :
    grid t x y = cell 782 t x y := by
  induction t generalizing x y with
  | zero =>
    by_cases h : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h
      decide
    · have hout : ¬ (-((0 : ℕ) : ℤ) ≤ x ∧ x ≤ (0 : ℕ) ∧ -((0 : ℕ) : ℤ) ≤ y ∧ y ≤ (0 : ℕ)) := by
        omega
      simp only [grid, if_neg hout, cell, decide_eq_false_iff_not.mpr h]
  | succ t ih =>
    have prev (x y : ℤ) := ih (by omega) x y
    change grid (t + 1) x y = step (cell 782 t) x y
    simp only [step, ← prev]
    change grid (t + 1) x y = step (grid t) x y
    by_cases h : -((t + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ (t + 1 : ℕ) ∧
        -((t + 1 : ℕ) : ℤ) ≤ y ∧ y ≤ (t + 1 : ℕ)
    · let i : Fin (2 * (t + 1) + 1) := ⟨(x + (t + 1 : ℕ)).toNat, by omega⟩
      let j : Fin (2 * (t + 1) + 1) := ⟨(y + (t + 1 : ℕ)).toNat, by omega⟩
      have hi : ((i : ℕ) : ℤ) - ((t : ℤ) + 1) = x := by dsimp [i]; omega
      have hj : ((j : ℕ) : ℤ) - ((t : ℤ) + 1) = y := by dsimp [j]; omega
      simpa only [hi, hj] using transition t (by omega) i j
    · have outside (i j : ℤ) (hxi : x - 1 ≤ i ∧ i ≤ x + 1)
          (hyj : y - 1 ≤ j ∧ j ≤ y + 1) : grid t i j = false := by
        have hout : ¬ (-(t : ℤ) ≤ i ∧ i ≤ t ∧ -(t : ℤ) ≤ j ∧ j ≤ t) := by omega
        simp only [grid, if_neg hout]
      have hz : grid (t + 1) x y = false := by simp only [grid, if_neg h]
      rw [hz]
      simp only [step, outside x y (by omega) (by omega),
        outside (x + 1) y (by omega) (by omega), outside (x - 1) y (by omega) (by omega),
        outside x (y + 1) (by omega) (by omega), outside x (y - 1) (by omega) (by omega)]
      decide

private def axisValue (t : ℕ) : ℤ :=
  ∑ k ∈ range (t + 1), if grid t k 0 then (10 : ℤ) ^ (t - k) else 0

private theorem axis_eq (t : ℕ) (ht : t ≤ 32) : axisValue t = a t := by
  simp only [axisValue, a, gridCorrect t ht]

private theorem denominator_eq :
    ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) *
        (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) =
      1 - C (10 : ℚ) * X ^ 1 + C (100 : ℚ) * X ^ 2 - C (1000 : ℚ) * X ^ 3 - X ^ 8 +
        C (10 : ℚ) * X ^ 9 - C (100 : ℚ) * X ^ 10 + C (1000 : ℚ) * X ^ 11 := by
  simp only [map_ofNat]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a284025_R1.H3 := by
  unfold OMA.R_oeis_a284025_R1.H3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← gridCorrect 22 (by decide)]
    decide +kernel
  · rw [← gridCorrect 22 (by decide)]
    decide +kernel
  · intro k hk hgap
    rw [← gridCorrect 22 (by decide)]
    have hk8 : k ≤ 8 := by omega
    interval_cases k <;> decide +kernel
  · dsimp only
    intro n hn
    have useAxis : (fun j => (a j : ℚ)) =
        fun j => if j ≤ 32 then (axisValue j : ℚ) else a j := by
      funext j
      by_cases hj : j ≤ 32
      · rw [if_pos hj, axis_eq j hj]
      · rw [if_neg hj]
    rw [useAxis, denominator_eq]
    conv_rhs => simp only [← map_ofNat (C : ℚ →+* PowerSeries ℚ)]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
      coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C, coeff_X_pow, coeff_X, coeff_one]
    interval_cases n <;> decide +kernel

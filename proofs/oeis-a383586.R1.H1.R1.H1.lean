import OMAReductions.R_oeis_a383586_R1_H1_R1
import Mathlib

open OMA.S_oeis_a383586 OMA.R_oeis_a383586_R1

private def zeroFlag (a : State) : Bool := decide (∃ i : Fin 4, a i = 0)

private theorem zero_sound (a : State) (h : zeroFlag a = true) : hasZero a := by
  change ∃ i : Fin 4, a i = 0
  exact of_decide_eq_true h

private def next (a : State) (i j : Fin 4) : State :=
  Function.update (Function.update a i (2 * a i)) j (a j - a i)

private def readI (code : ℕ) : Fin 4 := ⟨code / 4 % 4, Nat.mod_lt _ (by decide)⟩

private def readJ (code : ℕ) : Fin 4 := ⟨code % 4, Nat.mod_lt _ (by decide)⟩

/-- Check an encoded sequence of moves, starting with the low nibble. -/
private def run : ℕ → ℕ → State → Bool
  | 0, _, a => zeroFlag a
  | k + 1, code, a =>
    if zeroFlag a = true then true
    else
      let i := readI code
      let j := readJ code
      if i ≠ j ∧ a i ≤ a j then run k (code / 16) (next a i j) else false

private theorem run_sound (k code : ℕ) (a : State) (h : run k code a = true) :
    canEmptyWithin k a := by
  induction k generalizing code a with
  | zero => exact zero_sound a h
  | succ k ih =>
    by_cases hz : zeroFlag a = true
    · exact Or.inl (zero_sound a hz)
    · let i := readI code
      let j := readJ code
      change (if zeroFlag a = true then true else
        if i ≠ j ∧ a i ≤ a j then run k (code / 16) (next a i j) else false) = true at h
      by_cases hl : i ≠ j ∧ a i ≤ a j
      · rw [if_neg hz, if_pos hl] at h
        exact Or.inr ⟨next a i j, ⟨i, j, hl.1, hl.2, rfl⟩, ih _ _ h⟩
      · rw [if_neg hz, if_neg hl] at h
        cases h

private theorem liftRow (S k w x y length : ℕ) (rows : Array ℕ) (hxy : x ≤ y)
    (hhi : y < x + length)
    (hrows : ∀ j : Fin length, run k (rows.getD j.val 0)
      ![w, x, x + j.val, S - w - x - (x + j.val)] = true) :
    canEmptyWithin k ![w, x, y, S - w - x - y] := by
  let j : Fin length := ⟨y - x, by omega⟩
  have he : x + j.val = y := by
    change x + (y - x) = y
    omega
  exact run_sound k (rows.getD j.val 0) _ (by simpa only [he] using hrows j)

private theorem diameterOfSorted (S k : ℕ)
    (h : ∀ w x y : ℕ, 0 < w → w ≤ x → x ≤ y → w + x + y + y ≤ S →
      canEmptyWithin k ![w, x, y, S - w - x - y]) :
    diameterAtMost S k := by
  intro a ha
  let c := a ∘ Tuple.sort a
  have hm : Monotone c := Tuple.monotone_sort a
  have ht : total c = S := (Equiv.sum_comp (Tuple.sort a) a).trans ha
  rw [total_eq] at ht
  have h01 := hm (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := hm (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := hm (show (2 : Fin 4) ≤ 3 by decide)
  have hc : canEmptyWithin k c := by
    by_cases h0 : c 0 = 0
    · cases k with
      | zero => exact ⟨0, h0⟩
      | succ k => exact Or.inl ⟨0, h0⟩
    · have h3 : c 3 = S - c 0 - c 1 - c 2 := by omega
      have he : c = ![c 0, c 1, c 2, S - c 0 - c 1 - c 2] := by
        rw [← h3]
        ext i
        fin_cases i <;> rfl
      have hsorted := h (c 0) (c 1) (c 2) (by omega) h01 h12 (by omega)
      rwa [← he] at hsorted
  have result := perm_ce k c (Tuple.sort a)⁻¹ hc
  simpa [c, Function.comp_assoc] using result

private def rows39_1_1 : Array ℕ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1]

private theorem checked39_1_1 : ∀ j : Fin 18, run 3 (rows39_1_1.getD j.val 0)
    ![1, 1, 1 + j.val, 39 - 1 - 1 - (1 + j.val)] = true := by
  decide +kernel

private def rows39_1_2 : Array ℕ := #[
  33, 1569, 561, 353, 545, 353, 353, 353, 353, 353, 353, 353,
  353, 353, 353, 2865, 2881]

private theorem checked39_1_2 : ∀ j : Fin 17, run 3 (rows39_1_2.getD j.val 0)
    ![1, 2, 2 + j.val, 39 - 1 - 2 - (2 + j.val)] = true := by
  decide +kernel

private def rows39_1_3 : Array ℕ := #[
  17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17,
  17, 17, 17]

private theorem checked39_1_3 : ∀ j : Fin 15, run 3 (rows39_1_3.getD j.val 0)
    ![1, 3, 3 + j.val, 39 - 1 - 3 - (3 + j.val)] = true := by
  decide +kernel

private def rows39_1_4 : Array ℕ := #[
  529, 1569, 545, 290, 290, 1633, 290, 290, 290, 290, 290, 290,
  2865, 2833]

private theorem checked39_1_4 : ∀ j : Fin 14, run 3 (rows39_1_4.getD j.val 0)
    ![1, 4, 4 + j.val, 39 - 1 - 4 - (4 + j.val)] = true := by
  decide +kernel

private def rows39_1_5 : Array ℕ := #[
  289, 289, 289, 289, 289, 289, 289, 289, 289, 289, 289, 289]

private theorem checked39_1_5 : ∀ j : Fin 12, run 3 (rows39_1_5.getD j.val 0)
    ![1, 5, 5 + j.val, 39 - 1 - 5 - (5 + j.val)] = true := by
  decide +kernel

private def rows39_1_6 : Array ℕ := #[
  545, 1569, 2993, 274, 1649, 274, 274, 274, 274, 2865, 2833]

private theorem checked39_1_6 : ∀ j : Fin 11, run 3 (rows39_1_6.getD j.val 0)
    ![1, 6, 6 + j.val, 39 - 1 - 6 - (6 + j.val)] = true := by
  decide +kernel

private def rows39_1_7 : Array ℕ := #[
  273, 273, 273, 273, 273, 273, 273, 273, 273]

private theorem checked39_1_7 : ∀ j : Fin 9, run 3 (rows39_1_7.getD j.val 0)
    ![1, 7, 7 + j.val, 39 - 1 - 7 - (7 + j.val)] = true := by
  decide +kernel

private def rows39_1_8 : Array ℕ := #[
  1587, 1569, 1571, 1570, 1643, 1891, 2865, 2833]

private theorem checked39_1_8 : ∀ j : Fin 8, run 3 (rows39_1_8.getD j.val 0)
    ![1, 8, 8 + j.val, 39 - 1 - 8 - (8 + j.val)] = true := by
  decide +kernel

private def rows39_1_9 : Array ℕ := #[
  1587, 1569, 1890, 1570, 1889, 2866]

private theorem checked39_1_9 : ∀ j : Fin 6, run 3 (rows39_1_9.getD j.val 0)
    ![1, 9, 9 + j.val, 39 - 1 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_1_10 : Array ℕ := #[
  1889, 1569, 1571, 2865, 2833]

private theorem checked39_1_10 : ∀ j : Fin 5, run 3 (rows39_1_10.getD j.val 0)
    ![1, 10, 10 + j.val, 39 - 1 - 10 - (10 + j.val)] = true := by
  decide +kernel

private def rows39_1_11 : Array ℕ := #[
  1587, 1569, 2866]

private theorem checked39_1_11 : ∀ j : Fin 3, run 3 (rows39_1_11.getD j.val 0)
    ![1, 11, 11 + j.val, 39 - 1 - 11 - (11 + j.val)] = true := by
  decide +kernel

private def rows39_1_12 : Array ℕ := #[
  2865, 2833]

private theorem checked39_1_12 : ∀ j : Fin 2, run 3 (rows39_1_12.getD j.val 0)
    ![1, 12, 12 + j.val, 39 - 1 - 12 - (12 + j.val)] = true := by
  decide +kernel

private theorem covers39_1 (x y : ℕ) (hwx : 1 ≤ x) (hxy : x ≤ y)
    (hs : 1 + x + y + y ≤ 39) : canEmptyWithin 3 ![1, x, y, 39 - 1 - x - y] := by
  have hmax : x ≤ 12 := by omega
  interval_cases x
  · exact liftRow 39 3 1 1 y 18 rows39_1_1 hxy (by omega) checked39_1_1
  · exact liftRow 39 3 1 2 y 17 rows39_1_2 hxy (by omega) checked39_1_2
  · exact liftRow 39 3 1 3 y 15 rows39_1_3 hxy (by omega) checked39_1_3
  · exact liftRow 39 3 1 4 y 14 rows39_1_4 hxy (by omega) checked39_1_4
  · exact liftRow 39 3 1 5 y 12 rows39_1_5 hxy (by omega) checked39_1_5
  · exact liftRow 39 3 1 6 y 11 rows39_1_6 hxy (by omega) checked39_1_6
  · exact liftRow 39 3 1 7 y 9 rows39_1_7 hxy (by omega) checked39_1_7
  · exact liftRow 39 3 1 8 y 8 rows39_1_8 hxy (by omega) checked39_1_8
  · exact liftRow 39 3 1 9 y 6 rows39_1_9 hxy (by omega) checked39_1_9
  · exact liftRow 39 3 1 10 y 5 rows39_1_10 hxy (by omega) checked39_1_10
  · exact liftRow 39 3 1 11 y 3 rows39_1_11 hxy (by omega) checked39_1_11
  · exact liftRow 39 3 1 12 y 2 rows39_1_12 hxy (by omega) checked39_1_12

private def rows39_2_2 : Array ℕ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1]

private theorem checked39_2_2 : ∀ j : Fin 16, run 3 (rows39_2_2.getD j.val 0)
    ![2, 2, 2 + j.val, 39 - 2 - 2 - (2 + j.val)] = true := by
  decide +kernel

private def rows39_2_3 : Array ℕ := #[
  577, 33, 1569, 34, 1571, 561, 1570, 562, 1634, 545, 278, 546,
  2865, 2866, 2881]

private theorem checked39_2_3 : ∀ j : Fin 15, run 3 (rows39_2_3.getD j.val 0)
    ![2, 3, 3 + j.val, 39 - 2 - 3 - (3 + j.val)] = true := by
  decide +kernel

private def rows39_2_4 : Array ℕ := #[
  33, 353, 1569, 353, 561, 353, 353, 353, 545, 353, 353, 353,
  353]

private theorem checked39_2_4 : ∀ j : Fin 13, run 3 (rows39_2_4.getD j.val 0)
    ![2, 4, 4 + j.val, 39 - 2 - 4 - (4 + j.val)] = true := by
  decide +kernel

private def rows39_2_5 : Array ℕ := #[
  1587, 1601, 1569, 561, 1633, 530, 1570, 545, 2867, 2865, 2866, 2881]

private theorem checked39_2_5 : ∀ j : Fin 12, run 3 (rows39_2_5.getD j.val 0)
    ![2, 5, 5 + j.val, 39 - 2 - 5 - (5 + j.val)] = true := by
  decide +kernel

private def rows39_2_6 : Array ℕ := #[
  17, 17, 17, 17, 17, 17, 17, 17, 17, 17]

private theorem checked39_2_6 : ∀ j : Fin 10, run 3 (rows39_2_6.getD j.val 0)
    ![2, 6, 6 + j.val, 39 - 2 - 6 - (6 + j.val)] = true := by
  decide +kernel

private def rows39_2_7 : Array ℕ := #[
  1587, 529, 1569, 1649, 1571, 545, 2865, 546, 2833]

private theorem checked39_2_7 : ∀ j : Fin 9, run 3 (rows39_2_7.getD j.val 0)
    ![2, 7, 7 + j.val, 39 - 2 - 7 - (7 + j.val)] = true := by
  decide +kernel

private def rows39_2_8 : Array ℕ := #[
  529, 290, 1569, 1905, 545, 290, 290]

private theorem checked39_2_8 : ∀ j : Fin 7, run 3 (rows39_2_8.getD j.val 0)
    ![2, 8, 8 + j.val, 39 - 2 - 8 - (8 + j.val)] = true := by
  decide +kernel

private def rows39_2_9 : Array ℕ := #[
  1587, 530, 1569, 545, 2866, 2833]

private theorem checked39_2_9 : ∀ j : Fin 6, run 3 (rows39_2_9.getD j.val 0)
    ![2, 9, 9 + j.val, 39 - 2 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_2_10 : Array ℕ := #[
  289, 289, 289, 289]

private theorem checked39_2_10 : ∀ j : Fin 4, run 3 (rows39_2_10.getD j.val 0)
    ![2, 10, 10 + j.val, 39 - 2 - 10 - (10 + j.val)] = true := by
  decide +kernel

private def rows39_2_11 : Array ℕ := #[
  2865, 545, 2833]

private theorem checked39_2_11 : ∀ j : Fin 3, run 3 (rows39_2_11.getD j.val 0)
    ![2, 11, 11 + j.val, 39 - 2 - 11 - (11 + j.val)] = true := by
  decide +kernel

private def rows39_2_12 : Array ℕ := #[
  545]

private theorem checked39_2_12 : ∀ j : Fin 1, run 3 (rows39_2_12.getD j.val 0)
    ![2, 12, 12 + j.val, 39 - 2 - 12 - (12 + j.val)] = true := by
  decide +kernel

private theorem covers39_2 (x y : ℕ) (hwx : 2 ≤ x) (hxy : x ≤ y)
    (hs : 2 + x + y + y ≤ 39) : canEmptyWithin 3 ![2, x, y, 39 - 2 - x - y] := by
  have hmax : x ≤ 12 := by omega
  interval_cases x
  · exact liftRow 39 3 2 2 y 16 rows39_2_2 hxy (by omega) checked39_2_2
  · exact liftRow 39 3 2 3 y 15 rows39_2_3 hxy (by omega) checked39_2_3
  · exact liftRow 39 3 2 4 y 13 rows39_2_4 hxy (by omega) checked39_2_4
  · exact liftRow 39 3 2 5 y 12 rows39_2_5 hxy (by omega) checked39_2_5
  · exact liftRow 39 3 2 6 y 10 rows39_2_6 hxy (by omega) checked39_2_6
  · exact liftRow 39 3 2 7 y 9 rows39_2_7 hxy (by omega) checked39_2_7
  · exact liftRow 39 3 2 8 y 7 rows39_2_8 hxy (by omega) checked39_2_8
  · exact liftRow 39 3 2 9 y 6 rows39_2_9 hxy (by omega) checked39_2_9
  · exact liftRow 39 3 2 10 y 4 rows39_2_10 hxy (by omega) checked39_2_10
  · exact liftRow 39 3 2 11 y 3 rows39_2_11 hxy (by omega) checked39_2_11
  · exact liftRow 39 3 2 12 y 1 rows39_2_12 hxy (by omega) checked39_2_12

private def rows39_3_3 : Array ℕ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1]

private theorem checked39_3_3 : ∀ j : Fin 14, run 3 (rows39_3_3.getD j.val 0)
    ![3, 3, 3 + j.val, 39 - 3 - 3 - (3 + j.val)] = true := by
  decide +kernel

private def rows39_3_4 : Array ℕ := #[
  1587, 577, 33, 1569, 2993, 34, 1571, 1602, 561, 2865, 817, 562,
  2881]

private theorem checked39_3_4 : ∀ j : Fin 13, run 3 (rows39_3_4.getD j.val 0)
    ![3, 4, 4 + j.val, 39 - 3 - 4 - (4 + j.val)] = true := by
  decide +kernel

private def rows39_3_5 : Array ℕ := #[
  321, 33, 321, 1569, 321, 321, 321, 561, 817, 321, 321]

private theorem checked39_3_5 : ∀ j : Fin 11, run 3 (rows39_3_5.getD j.val 0)
    ![3, 5, 5 + j.val, 39 - 3 - 5 - (5 + j.val)] = true := by
  decide +kernel

private def rows39_3_6 : Array ℕ := #[
  33, 353, 353, 1569, 353, 353, 561, 353, 353, 2881]

private theorem checked39_3_6 : ∀ j : Fin 10, run 3 (rows39_3_6.getD j.val 0)
    ![3, 6, 6 + j.val, 39 - 3 - 6 - (6 + j.val)] = true := by
  decide +kernel

private def rows39_3_7 : Array ℕ := #[
  1587, 1601, 34, 1569, 817, 561, 2866, 787]

private theorem checked39_3_7 : ∀ j : Fin 8, run 3 (rows39_3_7.getD j.val 0)
    ![3, 7, 7 + j.val, 39 - 3 - 7 - (7 + j.val)] = true := by
  decide +kernel

private def rows39_3_8 : Array ℕ := #[
  1587, 34, 817, 1569, 561, 1905, 2881]

private theorem checked39_3_8 : ∀ j : Fin 7, run 3 (rows39_3_8.getD j.val 0)
    ![3, 8, 8 + j.val, 39 - 3 - 8 - (8 + j.val)] = true := by
  decide +kernel

private def rows39_3_9 : Array ℕ := #[
  17, 17, 17, 17, 17]

private theorem checked39_3_9 : ∀ j : Fin 5, run 3 (rows39_3_9.getD j.val 0)
    ![3, 9, 9 + j.val, 39 - 3 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_3_10 : Array ℕ := #[
  2865, 787, 529, 2833]

private theorem checked39_3_10 : ∀ j : Fin 4, run 3 (rows39_3_10.getD j.val 0)
    ![3, 10, 10 + j.val, 39 - 3 - 10 - (10 + j.val)] = true := by
  decide +kernel

private def rows39_3_11 : Array ℕ := #[
  1841, 529]

private theorem checked39_3_11 : ∀ j : Fin 2, run 3 (rows39_3_11.getD j.val 0)
    ![3, 11, 11 + j.val, 39 - 3 - 11 - (11 + j.val)] = true := by
  decide +kernel

private def rows39_3_12 : Array ℕ := #[
  529]

private theorem checked39_3_12 : ∀ j : Fin 1, run 3 (rows39_3_12.getD j.val 0)
    ![3, 12, 12 + j.val, 39 - 3 - 12 - (12 + j.val)] = true := by
  decide +kernel

private theorem covers39_3 (x y : ℕ) (hwx : 3 ≤ x) (hxy : x ≤ y)
    (hs : 3 + x + y + y ≤ 39) : canEmptyWithin 3 ![3, x, y, 39 - 3 - x - y] := by
  have hmax : x ≤ 12 := by omega
  interval_cases x
  · exact liftRow 39 3 3 3 y 14 rows39_3_3 hxy (by omega) checked39_3_3
  · exact liftRow 39 3 3 4 y 13 rows39_3_4 hxy (by omega) checked39_3_4
  · exact liftRow 39 3 3 5 y 11 rows39_3_5 hxy (by omega) checked39_3_5
  · exact liftRow 39 3 3 6 y 10 rows39_3_6 hxy (by omega) checked39_3_6
  · exact liftRow 39 3 3 7 y 8 rows39_3_7 hxy (by omega) checked39_3_7
  · exact liftRow 39 3 3 8 y 7 rows39_3_8 hxy (by omega) checked39_3_8
  · exact liftRow 39 3 3 9 y 5 rows39_3_9 hxy (by omega) checked39_3_9
  · exact liftRow 39 3 3 10 y 4 rows39_3_10 hxy (by omega) checked39_3_10
  · exact liftRow 39 3 3 11 y 2 rows39_3_11 hxy (by omega) checked39_3_11
  · exact liftRow 39 3 3 12 y 1 rows39_3_12 hxy (by omega) checked39_3_12

private def rows39_4_4 : Array ℕ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem checked39_4_4 : ∀ j : Fin 12, run 3 (rows39_4_4.getD j.val 0)
    ![4, 4, 4 + j.val, 39 - 4 - 4 - (4 + j.val)] = true := by
  decide +kernel

private def rows39_4_5 : Array ℕ := #[
  1587, 817, 577, 33, 1569, 803, 2865, 34, 2866, 801, 2881]

private theorem checked39_4_5 : ∀ j : Fin 11, run 3 (rows39_4_5.getD j.val 0)
    ![4, 5, 5 + j.val, 39 - 4 - 5 - (5 + j.val)] = true := by
  decide +kernel

private def rows39_4_6 : Array ℕ := #[
  577, 1666, 33, 803, 1569, 1906, 34, 801, 1571]

private theorem checked39_4_6 : ∀ j : Fin 9, run 3 (rows39_4_6.getD j.val 0)
    ![4, 6, 6 + j.val, 39 - 4 - 6 - (6 + j.val)] = true := by
  decide +kernel

private def rows39_4_7 : Array ℕ := #[
  2993, 33, 1633, 2865, 1569, 801, 1842, 2881]

private theorem checked39_4_7 : ∀ j : Fin 8, run 3 (rows39_4_7.getD j.val 0)
    ![4, 7, 7 + j.val, 39 - 4 - 7 - (7 + j.val)] = true := by
  decide +kernel

private def rows39_4_8 : Array ℕ := #[
  33, 353, 353, 801, 1569, 353]

private theorem checked39_4_8 : ∀ j : Fin 6, run 3 (rows39_4_8.getD j.val 0)
    ![4, 8, 8 + j.val, 39 - 4 - 8 - (8 + j.val)] = true := by
  decide +kernel

private def rows39_4_9 : Array ℕ := #[
  2865, 801, 1905, 34, 1569]

private theorem checked39_4_9 : ∀ j : Fin 5, run 3 (rows39_4_9.getD j.val 0)
    ![4, 9, 9 + j.val, 39 - 4 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_4_10 : Array ℕ := #[
  1587, 1841, 1601]

private theorem checked39_4_10 : ∀ j : Fin 3, run 3 (rows39_4_10.getD j.val 0)
    ![4, 10, 10 + j.val, 39 - 4 - 10 - (10 + j.val)] = true := by
  decide +kernel

private def rows39_4_11 : Array ℕ := #[
  1587, 2881]

private theorem checked39_4_11 : ∀ j : Fin 2, run 3 (rows39_4_11.getD j.val 0)
    ![4, 11, 11 + j.val, 39 - 4 - 11 - (11 + j.val)] = true := by
  decide +kernel

private theorem covers39_4 (x y : ℕ) (hwx : 4 ≤ x) (hxy : x ≤ y)
    (hs : 4 + x + y + y ≤ 39) : canEmptyWithin 3 ![4, x, y, 39 - 4 - x - y] := by
  have hmax : x ≤ 11 := by omega
  interval_cases x
  · exact liftRow 39 3 4 4 y 12 rows39_4_4 hxy (by omega) checked39_4_4
  · exact liftRow 39 3 4 5 y 11 rows39_4_5 hxy (by omega) checked39_4_5
  · exact liftRow 39 3 4 6 y 9 rows39_4_6 hxy (by omega) checked39_4_6
  · exact liftRow 39 3 4 7 y 8 rows39_4_7 hxy (by omega) checked39_4_7
  · exact liftRow 39 3 4 8 y 6 rows39_4_8 hxy (by omega) checked39_4_8
  · exact liftRow 39 3 4 9 y 5 rows39_4_9 hxy (by omega) checked39_4_9
  · exact liftRow 39 3 4 10 y 3 rows39_4_10 hxy (by omega) checked39_4_10
  · exact liftRow 39 3 4 11 y 2 rows39_4_11 hxy (by omega) checked39_4_11

private def rows39_5_5 : Array ℕ := #[
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem checked39_5_5 : ∀ j : Fin 10, run 3 (rows39_5_5.getD j.val 0)
    ![5, 5, 5 + j.val, 39 - 5 - 5 - (5 + j.val)] = true := by
  decide +kernel

private def rows39_5_6 : Array ℕ := #[
  1587, 2993, 1666, 2865, 33, 1569, 1842, 51, 2881]

private theorem checked39_5_6 : ∀ j : Fin 9, run 3 (rows39_5_6.getD j.val 0)
    ![5, 6, 6 + j.val, 39 - 5 - 6 - (6 + j.val)] = true := by
  decide +kernel

private def rows39_5_7 : Array ℕ := #[
  1587, 577, 2945, 33, 2866, 1569, 1858]

private theorem checked39_5_7 : ∀ j : Fin 7, run 3 (rows39_5_7.getD j.val 0)
    ![5, 7, 7 + j.val, 39 - 5 - 7 - (7 + j.val)] = true := by
  decide +kernel

private def rows39_5_8 : Array ℕ := #[
  2865, 1633, 33, 51, 2946, 1569]

private theorem checked39_5_8 : ∀ j : Fin 6, run 3 (rows39_5_8.getD j.val 0)
    ![5, 8, 8 + j.val, 39 - 5 - 8 - (8 + j.val)] = true := by
  decide +kernel

private def rows39_5_9 : Array ℕ := #[
  1587, 33, 1841, 1633]

private theorem checked39_5_9 : ∀ j : Fin 4, run 3 (rows39_5_9.getD j.val 0)
    ![5, 9, 9 + j.val, 39 - 5 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_5_10 : Array ℕ := #[
  33, 353, 2881]

private theorem checked39_5_10 : ∀ j : Fin 3, run 3 (rows39_5_10.getD j.val 0)
    ![5, 10, 10 + j.val, 39 - 5 - 10 - (10 + j.val)] = true := by
  decide +kernel

private def rows39_5_11 : Array ℕ := #[
  1857]

private theorem checked39_5_11 : ∀ j : Fin 1, run 3 (rows39_5_11.getD j.val 0)
    ![5, 11, 11 + j.val, 39 - 5 - 11 - (11 + j.val)] = true := by
  decide +kernel

private theorem covers39_5 (x y : ℕ) (hwx : 5 ≤ x) (hxy : x ≤ y)
    (hs : 5 + x + y + y ≤ 39) : canEmptyWithin 3 ![5, x, y, 39 - 5 - x - y] := by
  have hmax : x ≤ 11 := by omega
  interval_cases x
  · exact liftRow 39 3 5 5 y 10 rows39_5_5 hxy (by omega) checked39_5_5
  · exact liftRow 39 3 5 6 y 9 rows39_5_6 hxy (by omega) checked39_5_6
  · exact liftRow 39 3 5 7 y 7 rows39_5_7 hxy (by omega) checked39_5_7
  · exact liftRow 39 3 5 8 y 6 rows39_5_8 hxy (by omega) checked39_5_8
  · exact liftRow 39 3 5 9 y 4 rows39_5_9 hxy (by omega) checked39_5_9
  · exact liftRow 39 3 5 10 y 3 rows39_5_10 hxy (by omega) checked39_5_10
  · exact liftRow 39 3 5 11 y 1 rows39_5_11 hxy (by omega) checked39_5_11

private def rows39_6_6 : Array ℕ := #[
  1, 1, 1, 1, 1, 1, 1, 1]

private theorem checked39_6_6 : ∀ j : Fin 8, run 3 (rows39_6_6.getD j.val 0)
    ![6, 6, 6 + j.val, 39 - 6 - 6 - (6 + j.val)] = true := by
  decide +kernel

private def rows39_6_7 : Array ℕ := #[
  2865, 51, 646, 2866, 577, 33, 1569]

private theorem checked39_6_7 : ∀ j : Fin 7, run 3 (rows39_6_7.getD j.val 0)
    ![6, 7, 7 + j.val, 39 - 6 - 7 - (7 + j.val)] = true := by
  decide +kernel

private def rows39_6_8 : Array ℕ := #[
  99, 1858, 577, 1841, 33]

private theorem checked39_6_8 : ∀ j : Fin 5, run 3 (rows39_6_8.getD j.val 0)
    ![6, 8, 8 + j.val, 39 - 6 - 8 - (8 + j.val)] = true := by
  decide +kernel

private def rows39_6_9 : Array ℕ := #[
  1841, 642, 278, 33]

private theorem checked39_6_9 : ∀ j : Fin 4, run 3 (rows39_6_9.getD j.val 0)
    ![6, 9, 9 + j.val, 39 - 6 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_6_10 : Array ℕ := #[
  321, 49]

private theorem checked39_6_10 : ∀ j : Fin 2, run 3 (rows39_6_10.getD j.val 0)
    ![6, 10, 10 + j.val, 39 - 6 - 10 - (10 + j.val)] = true := by
  decide +kernel

private def rows39_6_11 : Array ℕ := #[
  2881]

private theorem checked39_6_11 : ∀ j : Fin 1, run 3 (rows39_6_11.getD j.val 0)
    ![6, 11, 11 + j.val, 39 - 6 - 11 - (11 + j.val)] = true := by
  decide +kernel

private theorem covers39_6 (x y : ℕ) (hwx : 6 ≤ x) (hxy : x ≤ y)
    (hs : 6 + x + y + y ≤ 39) : canEmptyWithin 3 ![6, x, y, 39 - 6 - x - y] := by
  have hmax : x ≤ 11 := by omega
  interval_cases x
  · exact liftRow 39 3 6 6 y 8 rows39_6_6 hxy (by omega) checked39_6_6
  · exact liftRow 39 3 6 7 y 7 rows39_6_7 hxy (by omega) checked39_6_7
  · exact liftRow 39 3 6 8 y 5 rows39_6_8 hxy (by omega) checked39_6_8
  · exact liftRow 39 3 6 9 y 4 rows39_6_9 hxy (by omega) checked39_6_9
  · exact liftRow 39 3 6 10 y 2 rows39_6_10 hxy (by omega) checked39_6_10
  · exact liftRow 39 3 6 11 y 1 rows39_6_11 hxy (by omega) checked39_6_11

private def rows39_7_7 : Array ℕ := #[
  1, 1, 1, 1, 1, 1]

private theorem checked39_7_7 : ∀ j : Fin 6, run 3 (rows39_7_7.getD j.val 0)
    ![7, 7, 7 + j.val, 39 - 7 - 7 - (7 + j.val)] = true := by
  decide +kernel

private def rows39_7_8 : Array ℕ := #[
  2945, 1841, 49, 833, 2881]

private theorem checked39_7_8 : ∀ j : Fin 5, run 3 (rows39_7_8.getD j.val 0)
    ![7, 8, 8 + j.val, 39 - 7 - 8 - (8 + j.val)] = true := by
  decide +kernel

private def rows39_7_9 : Array ℕ := #[
  49, 1682, 833]

private theorem checked39_7_9 : ∀ j : Fin 3, run 3 (rows39_7_9.getD j.val 0)
    ![7, 9, 9 + j.val, 39 - 7 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_7_10 : Array ℕ := #[
  99, 577]

private theorem checked39_7_10 : ∀ j : Fin 2, run 3 (rows39_7_10.getD j.val 0)
    ![7, 10, 10 + j.val, 39 - 7 - 10 - (10 + j.val)] = true := by
  decide +kernel

private theorem covers39_7 (x y : ℕ) (hwx : 7 ≤ x) (hxy : x ≤ y)
    (hs : 7 + x + y + y ≤ 39) : canEmptyWithin 3 ![7, x, y, 39 - 7 - x - y] := by
  have hmax : x ≤ 10 := by omega
  interval_cases x
  · exact liftRow 39 3 7 7 y 6 rows39_7_7 hxy (by omega) checked39_7_7
  · exact liftRow 39 3 7 8 y 5 rows39_7_8 hxy (by omega) checked39_7_8
  · exact liftRow 39 3 7 9 y 3 rows39_7_9 hxy (by omega) checked39_7_9
  · exact liftRow 39 3 7 10 y 2 rows39_7_10 hxy (by omega) checked39_7_10

private def rows39_8_8 : Array ℕ := #[
  1, 1, 1, 1]

private theorem checked39_8_8 : ∀ j : Fin 4, run 3 (rows39_8_8.getD j.val 0)
    ![8, 8, 8 + j.val, 39 - 8 - 8 - (8 + j.val)] = true := by
  decide +kernel

private def rows39_8_9 : Array ℕ := #[
  99, 1559, 2881]

private theorem checked39_8_9 : ∀ j : Fin 3, run 3 (rows39_8_9.getD j.val 0)
    ![8, 9, 9 + j.val, 39 - 8 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_8_10 : Array ℕ := #[
  99]

private theorem checked39_8_10 : ∀ j : Fin 1, run 3 (rows39_8_10.getD j.val 0)
    ![8, 10, 10 + j.val, 39 - 8 - 10 - (10 + j.val)] = true := by
  decide +kernel

private theorem covers39_8 (x y : ℕ) (hwx : 8 ≤ x) (hxy : x ≤ y)
    (hs : 8 + x + y + y ≤ 39) : canEmptyWithin 3 ![8, x, y, 39 - 8 - x - y] := by
  have hmax : x ≤ 10 := by omega
  interval_cases x
  · exact liftRow 39 3 8 8 y 4 rows39_8_8 hxy (by omega) checked39_8_8
  · exact liftRow 39 3 8 9 y 3 rows39_8_9 hxy (by omega) checked39_8_9
  · exact liftRow 39 3 8 10 y 1 rows39_8_10 hxy (by omega) checked39_8_10

private def rows39_9_9 : Array ℕ := #[
  1, 1]

private theorem checked39_9_9 : ∀ j : Fin 2, run 3 (rows39_9_9.getD j.val 0)
    ![9, 9, 9 + j.val, 39 - 9 - 9 - (9 + j.val)] = true := by
  decide +kernel

private def rows39_9_10 : Array ℕ := #[
  2881]

private theorem checked39_9_10 : ∀ j : Fin 1, run 3 (rows39_9_10.getD j.val 0)
    ![9, 10, 10 + j.val, 39 - 9 - 10 - (10 + j.val)] = true := by
  decide +kernel

private theorem covers39_9 (x y : ℕ) (hwx : 9 ≤ x) (hxy : x ≤ y)
    (hs : 9 + x + y + y ≤ 39) : canEmptyWithin 3 ![9, x, y, 39 - 9 - x - y] := by
  have hmax : x ≤ 10 := by omega
  interval_cases x
  · exact liftRow 39 3 9 9 y 2 rows39_9_9 hxy (by omega) checked39_9_9
  · exact liftRow 39 3 9 10 y 1 rows39_9_10 hxy (by omega) checked39_9_10

private theorem diameter39 : diameterAtMost 39 3 := by
  apply diameterOfSorted
  intro w x y hw hwx hxy hs
  have hmax : w ≤ 9 := by omega
  interval_cases w
  · exact covers39_1 x y hwx hxy hs
  · exact covers39_2 x y hwx hxy hs
  · exact covers39_3 x y hwx hxy hs
  · exact covers39_4 x y hwx hxy hs
  · exact covers39_5 x y hwx hxy hs
  · exact covers39_6 x y hwx hxy hs
  · exact covers39_7 x y hwx hxy hs
  · exact covers39_8 x y hwx hxy hs
  · exact covers39_9 x y hwx hxy hs

theorem OMA.solution : OMA.R_oeis_a383586_R1_H1_R1.H1 := by
  refine ⟨diameter39, ?_⟩
  intro e he
  interval_cases e
  · exact not_d0 39 (by decide)
  · exact not_d1 39 (by decide)
  · exact not_d2 39 (by decide)

import OMAReductions.R_oeis_a284025_R1

namespace OMA.A284025H2

open OMA.S_oeis_a284025

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-! ### The grid up to `t = 22`

`gridRow t y` has bit `x` set when the canonical cell `(x, y)`, `y ≤ x`, is ON after `t` steps. -/

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 1, 0 => 3 | 2, 0 => 7 | 3, 0 => 13 | 3, 1 => 4
  | 4, 0 => 25 | 4, 1 => 4 | 5, 0 => 59 | 5, 1 => 20 | 6, 0 => 127
  | 6, 1 => 22 | 6, 2 => 16 | 7, 0 => 215 | 7, 1 => 66 | 7, 2 => 56
  | 7, 3 => 16 | 8, 0 => 407 | 8, 1 => 72 | 8, 2 => 40 | 8, 3 => 24
  | 9, 0 => 957 | 9, 1 => 328 | 9, 2 => 32 | 9, 3 => 24 | 10, 0 => 2029
  | 10, 1 => 328 | 10, 2 => 288 | 10, 3 => 16 | 11, 0 => 3429 | 11, 1 => 1112
  | 11, 2 => 936 | 11, 3 => 272 | 12, 0 => 6437 | 12, 1 => 1136 | 12, 2 => 696
  | 12, 3 => 280 | 12, 4 => 256 | 13, 0 => 15245 | 13, 1 => 5476 | 13, 2 => 656
  | 13, 3 => 264 | 13, 4 => 896 | 13, 5 => 256 | 14, 0 => 32665 | 14, 1 => 6116
  | 14, 2 => 5008 | 14, 3 => 264 | 14, 4 => 1984 | 14, 5 => 256 | 14, 6 => 256
  | 15, 0 => 55067 | 15, 1 => 17316 | 15, 2 => 14608 | 15, 3 => 5192 | 15, 4 => 3424
  | 15, 5 => 1088 | 15, 6 => 896 | 15, 7 => 256 | 16, 0 => 103967 | 16, 1 => 18854
  | 16, 2 => 10576 | 16, 3 => 7880 | 16, 4 => 2336 | 16, 5 => 1120 | 16, 6 => 704
  | 16, 7 => 384 | 17, 0 => 245271 | 17, 1 => 84130 | 17, 2 => 8656 | 17, 3 => 7048
  | 17, 4 => 2336 | 17, 5 => 1312 | 17, 6 => 576 | 17, 7 => 384 | 18, 0 => 518935
  | 18, 1 => 84640 | 18, 2 => 73936 | 18, 3 => 4904 | 18, 4 => 2144 | 18, 5 => 1408
  | 18, 6 => 576 | 18, 7 => 256 | 19, 0 => 876821 | 19, 1 => 285348 | 19, 2 => 239728
  | 19, 3 => 71464 | 19, 4 => 2624 | 19, 5 => 1408 | 19, 6 => 576 | 19, 7 => 256
  | 20, 0 => 1646865 | 20, 1 => 291500 | 20, 2 => 178544 | 20, 3 => 73128 | 20, 4 => 69184
  | 20, 5 => 1920 | 20, 6 => 576 | 20, 7 => 256 | 21, 0 => 3899667 | 21, 1 => 1402812
  | 21, 2 => 168432 | 21, 3 => 67816 | 21, 4 => 230464 | 21, 5 => 66176 | 21, 6 => 576
  | 21, 7 => 256 | 22, 0 => 8355843 | 22, 1 => 1568022 | 22, 2 => 1283232 | 22, 3 => 67656
  | 22, 4 => 508992 | 22, 5 => 66176 | 22, 6 => 67136 | 22, 7 => 256
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0_t0 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 0 + 1 → j.val ≤ i.val →
      stepGridVal 0 i.val j.val = gridVal (0 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0_t1 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 1 + 1 → j.val ≤ i.val →
      stepGridVal 1 i.val j.val = gridVal (1 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0_t2 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 2 + 1 → j.val ≤ i.val →
      stepGridVal 2 i.val j.val = gridVal (2 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0_t3 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 3 + 1 → j.val ≤ i.val →
      stepGridVal 3 i.val j.val = gridVal (3 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0_t4 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 4 + 1 → j.val ≤ i.val →
      stepGridVal 4 i.val j.val = gridVal (4 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0_t5 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 5 + 1 → j.val ≤ i.val →
      stepGridVal 5 i.val j.val = gridVal (5 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0_t6 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 6 + 1 → j.val ≤ i.val →
      stepGridVal 6 i.val j.val = gridVal (6 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0_t7 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 7 + 1 → j.val ≤ i.val →
      stepGridVal 7 i.val j.val = gridVal (7 + 1) i.val j.val := by
  decide

lemma gridStep0 (t : ℕ) (ht : t < 8) :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t + 0 + 1 → j.val ≤ i.val →
      stepGridVal (t + 0) i.val j.val = gridVal (t + 0 + 1) i.val j.val := by
  interval_cases t <;> first | exact gridStep0_t0 | exact gridStep0_t1 | exact gridStep0_t2 | exact gridStep0_t3 | exact gridStep0_t4 | exact gridStep0_t5 | exact gridStep0_t6 | exact gridStep0_t7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1_t0 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 8 + 1 → j.val ≤ i.val →
      stepGridVal 8 i.val j.val = gridVal (8 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1_t1 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 9 + 1 → j.val ≤ i.val →
      stepGridVal 9 i.val j.val = gridVal (9 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1_t2 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 10 + 1 → j.val ≤ i.val →
      stepGridVal 10 i.val j.val = gridVal (10 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1_t3 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 11 + 1 → j.val ≤ i.val →
      stepGridVal 11 i.val j.val = gridVal (11 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1_t4 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 12 + 1 → j.val ≤ i.val →
      stepGridVal 12 i.val j.val = gridVal (12 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1_t5 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 13 + 1 → j.val ≤ i.val →
      stepGridVal 13 i.val j.val = gridVal (13 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1_t6 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 14 + 1 → j.val ≤ i.val →
      stepGridVal 14 i.val j.val = gridVal (14 + 1) i.val j.val := by
  decide

lemma gridStep1 (t : ℕ) (ht : t < 7) :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t + 8 + 1 → j.val ≤ i.val →
      stepGridVal (t + 8) i.val j.val = gridVal (t + 8 + 1) i.val j.val := by
  interval_cases t <;> first | exact gridStep1_t0 | exact gridStep1_t1 | exact gridStep1_t2 | exact gridStep1_t3 | exact gridStep1_t4 | exact gridStep1_t5 | exact gridStep1_t6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2_t0 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 15 + 1 → j.val ≤ i.val →
      stepGridVal 15 i.val j.val = gridVal (15 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2_t1 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 16 + 1 → j.val ≤ i.val →
      stepGridVal 16 i.val j.val = gridVal (16 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2_t2 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 17 + 1 → j.val ≤ i.val →
      stepGridVal 17 i.val j.val = gridVal (17 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2_t3 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 18 + 1 → j.val ≤ i.val →
      stepGridVal 18 i.val j.val = gridVal (18 + 1) i.val j.val := by
  decide

lemma gridStep2 (t : ℕ) (ht : t < 4) :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t + 15 + 1 → j.val ≤ i.val →
      stepGridVal (t + 15) i.val j.val = gridVal (t + 15 + 1) i.val j.val := by
  interval_cases t <;> first | exact gridStep2_t0 | exact gridStep2_t1 | exact gridStep2_t2 | exact gridStep2_t3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3_t0 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 19 + 1 → j.val ≤ i.val →
      stepGridVal 19 i.val j.val = gridVal (19 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3_t1 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 20 + 1 → j.val ≤ i.val →
      stepGridVal 20 i.val j.val = gridVal (20 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3_t2 :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ 21 + 1 → j.val ≤ i.val →
      stepGridVal 21 i.val j.val = gridVal (21 + 1) i.val j.val := by
  decide

lemma gridStep3 (t : ℕ) (ht : t < 3) :
    ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t + 19 + 1 → j.val ≤ i.val →
      stepGridVal (t + 19) i.val j.val = gridVal (t + 19 + 1) i.val j.val := by
  interval_cases t <;> first | exact gridStep3_t0 | exact gridStep3_t1 | exact gridStep3_t2

lemma gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  have hi : i < 23 := by omega
  have hj : j < 12 := by omega
  by_cases h0 : t < 8
  · exact gridStep0 t h0 ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h1 : t < 15
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    exact gridStep1 u (by omega) ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h2 : t < 19
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 15 := ⟨t - 15, by omega⟩
    exact gridStep2 u (by omega) ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 19 := ⟨t - 19, by omega⟩
  exact gridStep3 u (by omega) ⟨i, hi⟩ ⟨j, hj⟩ hij hji


lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
    cell 782 t i j = gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      suffices step : ∀ u v : ℕ, u + v ≤ t + 1 → v ≤ u →
          cell 782 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← cell_swap, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok t u v (by omega) huv hvu

/-! ### The edge band, for `t ≥ 22`

Bit `e` of `bandRow r y` is the cell `(t + 1 - e - y, y)` for any `t ≥ 22` with `t % 8 = r`
(`e + 2y ≤ 16`). `tv r y k` reads it at `k = e + 2`, and is OFF for `k < 2` (outside the
diamond). -/

private def bandRow : ℕ → ℕ → ℕ
  | 0, 0 => 422 | 0, 1 => 11044 | 0, 2 => 6804 | 0, 3 => 444 | 0, 4 => 292
  | 0, 5 => 68 | 0, 6 => 20 | 0, 7 => 4 | 1, 0 => 1006 | 1, 1 => 21578
  | 1, 2 => 5896 | 1, 3 => 472 | 1, 4 => 72 | 1, 5 => 40 | 1, 6 => 8
  | 2, 0 => 3454 | 2, 1 => 10900 | 2, 2 => 3090 | 2, 3 => 400 | 2, 4 => 16
  | 2, 5 => 80 | 2, 6 => 16 | 3, 0 => 4310 | 3, 1 => 21922 | 3, 2 => 4270
  | 3, 3 => 930 | 3, 4 => 160 | 3, 5 => 32 | 4, 0 => 8486 | 4, 1 => 10692
  | 4, 2 => 2516 | 4, 3 => 1476 | 4, 4 => 450 | 4, 5 => 64 | 5, 0 => 16622
  | 5, 1 => 31146 | 5, 2 => 4392 | 5, 3 => 264 | 5, 4 => 270 | 5, 5 => 2
  | 6, 0 => 510 | 6, 1 => 23540 | 6, 2 => 2674 | 6, 3 => 528 | 6, 4 => 62
  | 6, 5 => 4 | 6, 6 => 2 | 7, 0 => 470 | 7, 1 => 5570 | 7, 2 => 7246
  | 7, 3 => 1162 | 7, 4 => 214 | 7, 5 => 34 | 7, 6 => 14 | 7, 7 => 2
  | _, _ => 0

private def tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert_r0 :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv 0 y.val (e.val + 1)) (tv 0 y.val e.val) (tv 0 y.val (e.val + 2))
        (tv 0 (y.val + 1) e.val)
        (if y.val = 0 then tv 0 1 e.val else tv 0 (y.val - 1) (e.val + 2)) =
      tv ((0 + 1) % 8) y.val (e.val + 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert_r1 :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv 1 y.val (e.val + 1)) (tv 1 y.val e.val) (tv 1 y.val (e.val + 2))
        (tv 1 (y.val + 1) e.val)
        (if y.val = 0 then tv 1 1 e.val else tv 1 (y.val - 1) (e.val + 2)) =
      tv ((1 + 1) % 8) y.val (e.val + 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert_r2 :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv 2 y.val (e.val + 1)) (tv 2 y.val e.val) (tv 2 y.val (e.val + 2))
        (tv 2 (y.val + 1) e.val)
        (if y.val = 0 then tv 2 1 e.val else tv 2 (y.val - 1) (e.val + 2)) =
      tv ((2 + 1) % 8) y.val (e.val + 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert_r3 :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv 3 y.val (e.val + 1)) (tv 3 y.val e.val) (tv 3 y.val (e.val + 2))
        (tv 3 (y.val + 1) e.val)
        (if y.val = 0 then tv 3 1 e.val else tv 3 (y.val - 1) (e.val + 2)) =
      tv ((3 + 1) % 8) y.val (e.val + 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert_r4 :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv 4 y.val (e.val + 1)) (tv 4 y.val e.val) (tv 4 y.val (e.val + 2))
        (tv 4 (y.val + 1) e.val)
        (if y.val = 0 then tv 4 1 e.val else tv 4 (y.val - 1) (e.val + 2)) =
      tv ((4 + 1) % 8) y.val (e.val + 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert_r5 :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv 5 y.val (e.val + 1)) (tv 5 y.val e.val) (tv 5 y.val (e.val + 2))
        (tv 5 (y.val + 1) e.val)
        (if y.val = 0 then tv 5 1 e.val else tv 5 (y.val - 1) (e.val + 2)) =
      tv ((5 + 1) % 8) y.val (e.val + 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert_r6 :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv 6 y.val (e.val + 1)) (tv 6 y.val e.val) (tv 6 y.val (e.val + 2))
        (tv 6 (y.val + 1) e.val)
        (if y.val = 0 then tv 6 1 e.val else tv 6 (y.val - 1) (e.val + 2)) =
      tv ((6 + 1) % 8) y.val (e.val + 2) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert_r7 :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv 7 y.val (e.val + 1)) (tv 7 y.val e.val) (tv 7 y.val (e.val + 2))
        (tv 7 (y.val + 1) e.val)
        (if y.val = 0 then tv 7 1 e.val else tv 7 (y.val - 1) (e.val + 2)) =
      tv ((7 + 1) % 8) y.val (e.val + 2) := by
  decide

lemma bandCert (r : ℕ) (hr : r < 8) :
    ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv r y.val (e.val + 1)) (tv r y.val e.val) (tv r y.val (e.val + 2))
        (tv r (y.val + 1) e.val)
        (if y.val = 0 then tv r 1 e.val else tv r (y.val - 1) (e.val + 2)) =
      tv ((r + 1) % 8) y.val (e.val + 2) := by
  interval_cases r <;> first | exact bandCert_r0 | exact bandCert_r1 | exact bandCert_r2 | exact bandCert_r3 | exact bandCert_r4 | exact bandCert_r5 | exact bandCert_r6 | exact bandCert_r7

lemma tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
  decide

/-- The band at time `t`, read in the frame moving with the front. -/
private def Inv (t : ℕ) : Prop :=
  ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
    cell 782 t x j = tv (t % 8) y k

lemma inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
    (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
  cell_outside t x j (by subst hj; omega)

lemma inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
    simp [tv, hk]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  subst hj
  rw [cell_succ]
  have h1 := ih x y y (e + 1) rfl (by omega) (by omega)
  have h2 := ih (x + 1) y y e rfl (by omega) (by omega)
  have h3 := ih (x - 1) y y (e + 2) rfl (by omega) (by omega)
  have h4 := ih x ((y : ℤ) + 1) (y + 1) e (by omega) (by omega) (by omega)
  have h5 : cell 782 t x ((y : ℤ) - 1) =
      (if y = 0 then tv (t % 8) 1 e else tv (t % 8) (y - 1) (e + 2)) := by
    split_ifs with hy0
    · subst hy0
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, cell_neg_j]
      exact ih x 1 1 e (by norm_num) (by omega) (by omega)
    · exact ih x ((y : ℤ) - 1) (y - 1) (e + 2) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4, h5, show (t + 1) % 8 = (t % 8 + 1) % 8 by omega]
  exact bandCert (t % 8) (Nat.mod_lt _ (by decide : 0 < 8)) ⟨y, by omega⟩ ⟨e, by omega⟩ hb


lemma inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
    gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
  decide

lemma inv_base : Inv 22 := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
    simp [tv, hk]
  · subst hj
    rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
    exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

private theorem band_invariant (t : ℕ) (ht : 22 ≤ t) : Inv t := by
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

lemma tip_zero (t : ℕ) (ht : 22 ≤ t) :
    cell 782 t ((t - 14 : ℕ) : ℤ) 0 = false ∧
    cell 782 t ((t - 15 : ℕ) : ℤ) 0 = false := by
  have hI := band_invariant t ht
  have h17 := hI ((t - 14 : ℕ) : ℤ) 0 0 17 (by simp) (by omega) (by omega)
  have h18 := hI ((t - 15 : ℕ) : ℤ) 0 0 18 (by simp) (by omega) (by omega)
  have he17 : tv (t % 8) 0 17 = false := (tvEdge ⟨t % 8, Nat.mod_lt _ (by decide : 0 < 8)⟩).1
  have he18 : tv (t % 8) 0 18 = false := (tvEdge ⟨t % 8, Nat.mod_lt _ (by decide : 0 < 8)⟩).2
  exact ⟨by simpa only [he17] using h17, by simpa only [he18] using h18⟩

lemma tail_period (t : ℕ) (ht : 22 ≤ t) :
    (∑ d ∈ Finset.range 14,
      if cell 782 (t + 8) ((t + 8 - d : ℕ) : ℤ) 0 then (10 : ℤ) ^ d else 0) =
    ∑ d ∈ Finset.range 14,
      if cell 782 t ((t - d : ℕ) : ℤ) 0 then (10 : ℤ) ^ d else 0 := by
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_range.mp hd
  have hI := band_invariant t ht
  have hI8 := band_invariant (t + 8) (by omega)
  have hphase : (t + 8) % 8 = t % 8 := by omega
  have h1 := hI ((t - d : ℕ) : ℤ) 0 0 (d + 3) (by simp) (by omega) (by omega)
  have h2 := hI8 ((t + 8 - d : ℕ) : ℤ) 0 0 (d + 3) (by simp) (by omega) (by omega)
  rw [h1, h2, hphase]

end OMA.A284025H2

theorem OMA.solution : OMA.R_oeis_a284025_R1.H2 := by
  constructor
  · exact OMA.A284025H2.tip_zero
  · dsimp only
    intro t ht
    exact OMA.A284025H2.tail_period t ht

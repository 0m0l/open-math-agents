import OMAReductions.R_oeis_a284025_R1
-- Credit: @drdedge
-- Adapts the interior argument of A284027.R3, receipt 128598 by @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284027.R1.lean
-- Credit: @qu1r0ra
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284027.R1.H2.R3.H1.R1.H2.R2.lean
-- Uses the parity and axis arguments of @thehalvo, @Rakushiroii and @NOELOO6.
-- The diagonal method was inspired by @alan008 in PR #313654.

namespace OMA.R_oeis_a284025_R1_H1_R3
open OMA.S_oeis_a284025
/- A diagonal guard with a fallback pair, and an alternating ring in either
orientation. All assumptions concern even times on the exterior. The reflected
five-cell block and the ring protect the interior, including the support at (2,1). -/
def H1 : Prop := ∀ t : ℕ, 258 ≤ t → t%2=0 →
  cell 782 t 19 17 = true ∨ (cell 782 t 18 16 = true ∧ cell 782 t 20 18 = true)
def H2 : Prop := ∀ t : ℕ, 258 ≤ t → t%2=0 →
  cell 782 t 19 9 = cell 782 t 17 7 ∧ cell 782 t 19 7 = cell 782 t 17 9 ∧
  cell 782 t 19 9 ≠ cell 782 t 19 7
section
private theorem cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j =
      (fun (c e w n s : Bool) => if e.toNat + w.toNat + n.toNat + s.toNat = 0 then c
       else decide (e.toNat + w.toNat + n.toNat + s.toNat = 1 ∨ e.toNat + w.toNat + n.toNat + s.toNat = 4))
      (cell 782 t i j) (cell 782 t (i + 1) j) (cell 782 t (i - 1) j)
      (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  simp only [cell]
  generalize cell 782 t i j = c
  generalize cell 782 t (i+1) j = e
  generalize cell 782 t (i-1) j = w
  generalize cell 782 t i (j+1) = n
  generalize cell 782 t i (j-1) = s
  revert c e w n s
  decide +kernel

private lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
private lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

private lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

private lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

private lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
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
set_option maxHeartbeats 25000000 in
private theorem earlyStates :
    (∀ t : ℕ, 22 ≤ t → t < 29 → cell 782 t 1 0 = decide (t%4=1 ∨ t%4=2)) ∧
    (
    cell 782 29 1 0 = true ∧ cell 782 29 1 1 = false ∧
    (∀ t : ℕ, 22 ≤ t → t < 29 → cell 782 t 2 0 = false) ∧
    (cell 782 29 2 0 = false ∧
      cell 782 29 2 1 = true ∧
      cell 782 29 2 2 = false ∧
      cell 782 29 3 1 = false ∧
      cell 782 29 3 2 = false ∧
      cell 782 29 3 3 = false ∧
      cell 782 29 4 1 = true ∧
      cell 782 29 4 2 = false ∧
      cell 782 29 4 3 = true ∧
      cell 782 29 5 1 = false ∧
      cell 782 29 5 2 = true ∧
      cell 782 29 5 3 = false ∧
      cell 782 29 5 5 = false ∧
      cell 782 29 6 1 = true ∧
      cell 782 29 6 2 = false ∧
      cell 782 29 6 3 = false ∧
      cell 782 29 6 4 = true ∧
      cell 782 29 6 5 = false ∧
      cell 782 29 6 6 = true ∧
      cell 782 29 7 1 = false ∧
      cell 782 29 7 2 = true ∧
      cell 782 29 7 3 = true ∧
      cell 782 29 7 4 = false ∧
      cell 782 29 7 5 = true ∧
      cell 782 29 7 6 = false ∧
      cell 782 29 7 7 = false ∧
      cell 782 29 8 1 = true ∧
      cell 782 29 8 2 = false ∧
      cell 782 29 8 3 = false ∧
      cell 782 29 8 4 = false ∧
      cell 782 29 8 5 = false ∧
      cell 782 29 8 6 = true ∧
      cell 782 29 8 7 = false ∧
      cell 782 29 8 8 = true ∧
      cell 782 29 9 1 = false ∧
      cell 782 29 9 2 = true ∧
      cell 782 29 9 3 = true ∧
      cell 782 29 9 4 = false ∧
      cell 782 29 9 5 = true ∧
      cell 782 29 9 6 = false ∧
      cell 782 29 9 7 = false ∧
      cell 782 29 9 8 = false ∧
      cell 782 29 9 9 = true ∧
      cell 782 29 10 1 = true ∧
      cell 782 29 10 2 = false ∧
      cell 782 29 10 3 = false ∧
      cell 782 29 10 4 = true ∧
      cell 782 29 10 5 = false ∧
      cell 782 29 10 6 = true ∧
      cell 782 29 10 7 = false ∧
      cell 782 29 10 8 = true ∧
      cell 782 29 10 9 = false ∧
      cell 782 29 10 10 = false ∧
      cell 782 29 11 5 = false)) := by
  let gate (x a b c d : ℕ) : ℕ :=
    let any := a ||| b ||| c ||| d
    let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
    (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
  have bit_gate (x a b c d k : ℕ) :
      (gate x a b c d).testBit k = (782 : ℕ).testBit
        ((x.testBit k).toNat + 2*((a.testBit k).toNat + (b.testBit k).toNat +
         (c.testBit k).toNat + (d.testBit k).toNat)) := by
    simp only [gate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    generalize x.testBit k = p
    generalize a.testBit k = q
    generalize b.testBit k = r
    generalize c.testBit k = s
    generalize d.testBit k = t
    revert p q r s t
    decide +kernel

  let idx (n : ℕ) (i j : ℤ) := (n+i).toNat + (n+j).toNat * (2*n+1)
  let grid (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1)))
  have gz (n : ℕ) : grid n 0 = 1 <<< idx n 0 0 := rfl
  have gs (n t : ℕ) : grid n (t+1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
      (grid n t >>> (2*n+1)) (grid n t <<< (2*n+1)) := rfl
  have exact_grid (n t : ℕ) (i j : ℤ)
      (hi : - (n : ℤ) + t ≤ i ∧ i + t ≤ n)
      (hj : - (n : ℤ) + t ≤ j ∧ j + t ≤ n) :
      (grid n t).testBit (idx n i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      rw [gz, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      have h : (n+i).toNat ≤ 2*n := by omega
      constructor
      · intro e
        have eq : (n+j).toNat = (n+(0:ℤ)).toNat := by
          rcases lt_trichotomy (n+j).toNat (n+(0:ℤ)).toNat with l|l|l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
          · exact l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
        rw [eq] at e
        omega
      · rintro ⟨rfl,rfl⟩
        rfl
    | succ t ih =>
      have v : (n+j).toNat = (n+(j-1)).toNat + 1 := by omega
      have w : (n+(j+1)).toNat = (n+j).toNat + 1 := by omega
      have e : idx n i j = idx n i (j-1) + (2*n+1) := by
        unfold idx
        rw [v, Nat.add_mul, one_mul, add_assoc]
      have f : 2*n+1 + idx n i j = idx n i (j+1) := by
        unfold idx
        rw [w, Nat.add_mul, one_mul]
        omega
      have g : 1 + idx n i j = idx n (i+1) j := by unfold idx; omega
      have h : idx n i j = idx n (i-1) j + 1 := by unfold idx; omega
      rw [gs]
      rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, g, f,
        decide_eq_true (show idx n i j ≥ 1 by omega),
        decide_eq_true (show idx n i j ≥ 2*n+1 by omega),
        show idx n i j - 1 = idx n (i-1) j by omega,
        show idx n i j - (2*n+1) = idx n i (j-1) by omega,
        Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
        ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
        ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega), cell]

  have lo (t : ℕ) (h : 22 ≤ t) (u : t < 29) :
      cell 782 t 1 0 = decide (t%4=1 ∨ t%4=2) ∧ cell 782 t 2 0 = false := by
    rw [← exact_grid 44 t 1 0 (by omega) (by omega), ← exact_grid 44 t 2 0 (by omega) (by omega)]
    interval_cases t <;> decide +kernel
  refine ⟨fun t h u => (lo t h u).1,?_,?_,fun t h u => (lo t h u).2,?_⟩
  all_goals
    repeat' apply And.intro
  all_goals
    rw [← exact_grid 44 29 _ _ (by omega) (by omega)]
    decide +kernel

open PowerSeries in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private theorem certificates :
    (∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false) ∧
    (∀ t : ℕ, 22 ≤ t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
       cell 782 t 2 0 = false → ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 + 1 → cell 782 (t+1) x 0 = false) := by
  let rule782 (c e w n s : Bool) := if e.toNat + w.toNat + n.toNat + s.toNat = 0 then c
       else decide (e.toNat + w.toNat + n.toNat + s.toNat = 1 ∨ e.toNat + w.toNat + n.toNat + s.toNat = 4)
  let bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1



  let gridRow : ℕ → ℕ → ℕ := fun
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

  let gridVal (t i j : ℕ) : Bool :=
    if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

  have gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
    simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

  let stepGridVal (t i j : ℕ) : Bool :=
    rule782
      (gridVal t i j)
      (gridVal t (i + 1) j)
      (gridVal t (if i = 0 then 1 else i - 1) j)
      (gridVal t i (j + 1))
      (gridVal t i (if j = 0 then 1 else j - 1))



  have gridStep0 :
      ∀ t : Fin 8, ∀ i : Fin 23, ∀ j : Fin 12,
        i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
        stepGridVal (t.val) i.val j.val = gridVal (t.val + 1) i.val j.val := by
    decide +kernel



  have gridStep1 :
      ∀ t : Fin 7, ∀ i : Fin 23, ∀ j : Fin 12,
        i.val + j.val ≤ t.val + 8 + 1 → j.val ≤ i.val →
        stepGridVal (t.val + 8) i.val j.val = gridVal (t.val + 8 + 1) i.val j.val := by
    decide +kernel



  have gridStep2 :
      ∀ t : Fin 4, ∀ i : Fin 23, ∀ j : Fin 12,
        i.val + j.val ≤ t.val + 15 + 1 → j.val ≤ i.val →
        stepGridVal (t.val + 15) i.val j.val = gridVal (t.val + 15 + 1) i.val j.val := by
    decide +kernel



  have gridStep3 :
      ∀ t : Fin 3, ∀ i : Fin 23, ∀ j : Fin 12,
        i.val + j.val ≤ t.val + 19 + 1 → j.val ≤ i.val →
        stepGridVal (t.val + 19) i.val j.val = gridVal (t.val + 19 + 1) i.val j.val := by
    decide +kernel

  have gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
      stepGridVal t i j = gridVal (t + 1) i j := by
    have hi : i < 23 := by omega
    have hj : j < 12 := by omega
    by_cases h0 : t < 8
    · exact gridStep0 ⟨t, h0⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
    by_cases h1 : t < 15
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
      exact gridStep1 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
    by_cases h2 : t < 19
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 15 := ⟨t - 15, by omega⟩
      exact gridStep2 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 19 := ⟨t - 19, by omega⟩
    exact gridStep3 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji

  have natAbs_sub_one (k : ℕ) :
      ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
    cases k with
    | zero => rfl
    | succ k => simp

  have cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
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
        decide +kernel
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



  let bandRow : ℕ → ℕ → ℕ := fun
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

  let tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)



  have bandCert : ∀ r : Fin 8, ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
      rule782 (tv r.val y.val (e.val + 1)) (tv r.val y.val e.val) (tv r.val y.val (e.val + 2))
        (tv r.val (y.val + 1) e.val)
        (if y.val = 0 then tv r.val 1 e.val else tv r.val (y.val - 1) (e.val + 2)) =
      tv ((r.val + 1) % 8) y.val (e.val + 2) := by
    decide +kernel

  have tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
    decide +kernel


  let Inv (t : ℕ) : Prop :=
    ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
      cell 782 t x j = tv (t % 8) y k


  let Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

  have inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
      (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
    cell_outside t x j (by subst hj; omega)

  have inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
    intro x j y k hj hx hb
    by_cases hk : k < 2
    · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
      simp only [tv, if_pos hk]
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
    exact bandCert ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y, by omega⟩ ⟨e, by omega⟩ hb

  have mid_step (t : ℕ) (hI : Inv t) (hM : Mid t) (h2 : cell 782 t 2 0 = false) :
      Mid (t + 1) := by
    intro x hx3 hxt
    rw [cell_succ]
    have hr := tvEdge ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩
    have c1 : cell 782 t (x : ℤ) 0 = false := by
      by_cases h : x + 17 ≤ t + 1
      · exact hM x hx3 h
      · rw [hI (x : ℤ) 0 0 18 (by simp) (by omega) (by omega)]
        exact hr.2
    have c2 : cell 782 t ((x : ℤ) + 1) 0 = false := by
      by_cases h : x + 1 + 17 ≤ t + 1
      · have := hM (x + 1) (by omega) h
        push_cast at this
        exact this
      · rcases (show t + 2 - x = 17 ∨ t + 2 - x = 18 by omega) with h' | h'
        · rw [hI ((x : ℤ) + 1) 0 0 17 (by simp) (by omega) (by omega)]
          exact hr.1
        · rw [hI ((x : ℤ) + 1) 0 0 18 (by simp) (by omega) (by omega)]
          exact hr.2
    have c3 : cell 782 t ((x : ℤ) - 1) 0 = false := by
      by_cases h : x = 3
      · subst h
        rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num]
        exact h2
      · have := hM (x - 1) (by omega) (by omega)
        rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
    rw [c1, c2, c3, show (0 : ℤ) - 1 = -(0 + 1) by norm_num, cell_neg_j]
    cases cell 782 t (x : ℤ) (0 + 1) <;> rfl

  have inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
      gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
    decide +kernel

  have inv_base : Inv 22 := by
    intro x j y k hj hx hb
    by_cases hk : k < 2
    · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
      simp only [tv, if_pos hk]
    · subst hj
      rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
      exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

  have mid_base_fin : ∀ x : Fin 7, 3 ≤ x.val → gridVal 22 x.val 0 = false := by
    decide +kernel

  have mid_base : Mid 22 := by
    intro x h3 h
    rw [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast, Int.natAbs_zero]
    exact mid_base_fin ⟨x, by omega⟩ h3

  refine ⟨mid_base,?_⟩
  · intro t ht h h2
    apply mid_step t _ h h2
    clear h h2
    induction t, ht using Nat.le_induction with
    | base => exact inv_base
    | succ t ht ih => exact inv_step t ht ih
end
section
private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let u (a b c d e : Bool) := (782 : ℕ).testBit
    (a.toNat + 2 * (b.toNat + c.toNat + d.toNat + e.toNat))
  have step (n : ℕ) (x y : ℤ) :
      cell 782 (n + 1) x y = u (cell 782 n x y) (cell 782 n (x+1) y)
        (cell 782 n (x-1) y) (cell 782 n x (y+1)) (cell 782 n x (y-1)) := rfl
  have fixed (a b c d e : Bool) : u (u a b c d e) b c d e = u a b c d e := by
    unfold u
    revert a b c d e
    decide +kernel
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [step, dead (i+1) j (by omega), dead (i-1) j (by omega),
      dead i (j+1) (by omega), dead i (j-1) (by omega)]
    unfold u
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    rw [step (t+1), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega), step t i j, fixed]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 70000000 in
private theorem until34 (limit : ℕ)
    (off : ∀ t : ℕ, t < limit → 258 ≤ t → t%2 = 0 → cell 782 t 17 17 = false ∧ cell 782 t 18 8 = true) :
    (∀ t : ℕ, t ≤ limit → 258 ≤ t → cell 782 t 14 2 = false ∧ cell 782 t 14 3 = true ∧ cell 782 t 14 4 = false ∧
      cell 782 t 17 3 = false ∧ cell 782 t 16 4 = false ∧ cell 782 t 17 4 = true ∧ cell 782 t 16 5 = true ∧ cell 782 t 17 5 = false ∧ cell 782 t 17 6 = false) ∧
    (29 ≤ limit → limit%2 = 1 → cell 782 limit 11 4 = false ∧ cell 782 limit 12 5 = cell 782 limit 11 6) := by
  let gate (x a b c d : ℕ) : ℕ :=
    let any := a ||| b ||| c ||| d
    let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
    (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
  have bit_gate (x a b c d k : ℕ) :
      (gate x a b c d).testBit k = (782 : ℕ).testBit
        ((x.testBit k).toNat + 2*((a.testBit k).toNat + (b.testBit k).toNat +
         (c.testBit k).toNat + (d.testBit k).toNat)) := by
    simp only [gate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    generalize x.testBit k = p
    generalize a.testBit k = q
    generalize b.testBit k = r
    generalize c.testBit k = s
    generalize d.testBit k = t
    revert p q r s t
    decide +kernel

  let idx (n : ℕ) (i j : ℤ) := (n+i).toNat + (n+j).toNat * (2*n+1)
  let grid (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1)))
  have gz (n : ℕ) : grid n 0 = 1 <<< idx n 0 0 := rfl
  have gs (n t : ℕ) : grid n (t+1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
      (grid n t >>> (2*n+1)) (grid n t <<< (2*n+1)) := rfl
  have exact_grid (n t : ℕ) (i j : ℤ)
      (hi : - (n : ℤ) + t ≤ i ∧ i + t ≤ n)
      (hj : - (n : ℤ) + t ≤ j ∧ j + t ≤ n) :
      (grid n t).testBit (idx n i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      rw [gz, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      have h : (n+i).toNat ≤ 2*n := by omega
      constructor
      · intro e
        have eq : (n+j).toNat = (n+(0:ℤ)).toNat := by
          rcases lt_trichotomy (n+j).toNat (n+(0:ℤ)).toNat with l|l|l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
          · exact l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
        rw [eq] at e
        omega
      · rintro ⟨rfl,rfl⟩
        rfl
    | succ t ih =>
      have v : (n+j).toNat = (n+(j-1)).toNat + 1 := by omega
      have w : (n+(j+1)).toNat = (n+j).toNat + 1 := by omega
      have e : idx n i j = idx n i (j-1) + (2*n+1) := by
        unfold idx
        rw [v, Nat.add_mul, one_mul, add_assoc]
      have f : 2*n+1 + idx n i j = idx n i (j+1) := by
        unfold idx
        rw [w, Nat.add_mul, one_mul]
        omega
      have g : 1 + idx n i j = idx n (i+1) j := by unfold idx; omega
      have h : idx n i j = idx n (i-1) j + 1 := by unfold idx; omega
      rw [gs]
      rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, g, f,
        decide_eq_true (show idx n i j ≥ 1 by omega),
        decide_eq_true (show idx n i j ≥ 2*n+1 by omega),
        show idx n i j - 1 = idx n (i-1) j by omega,
        show idx n i j - (2*n+1) = idx n i (j-1) by omega,
        Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
        ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
        ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega), cell]

  have earlier (t : ℕ) (lo : 22 ≤ t) (hi : t < 43) :
      cell 782 t 2 0 = false ∧ (29 ≤ t → t%2 = 1 →
      cell 782 t 11 4 = false ∧ cell 782 t 12 5 = cell 782 t 11 6) := by
    rw [← exact_grid 56 t 2 0 (by omega) (by omega),
        ← exact_grid 56 t 11 4 (by omega) (by omega),
        ← exact_grid 56 t 12 5 (by omega) (by omega),
        ← exact_grid 56 t 11 6 (by omega) (by omega)]
    unfold grid idx gate
    interval_cases t <;> decide +kernel
  have through (cutoff : ℕ) (cap : cutoff ≤ limit)
      (pin : ∀ t : ℕ, 43 ≤ t → t < cutoff → t%2 = 1 →
        cell 782 t 13 4 = false ∨ cell 782 t 12 3 = false) (hc : 43 ≤ cutoff) :
      cell 782 cutoff 11 4 = false ∧ cell 782 cutoff 12 5 = cell 782 cutoff 11 6 ∧
      cell 782 cutoff 12 4 = true ∧ (258 ≤ cutoff → cell 782 cutoff 11 3 = true ∧ cell 782 cutoff 14 2 = false ∧ cell 782 cutoff 14 3 = true ∧ cell 782 cutoff 14 4 = false ∧ cell 782 cutoff 17 3 = false ∧ cell 782 cutoff 16 4 = false ∧ cell 782 cutoff 17 4 = true ∧ cell 782 cutoff 16 5 = true ∧ cell 782 cutoff 17 5 = false ∧ cell 782 cutoff 17 6 = false) := by
    let band (t : ℕ) := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
    have init (t : ℕ) (ht : 22 ≤ t) (hu : t ≤ 43) : band t := by
      induction t, ht using Nat.le_induction with
      | base => exact certificates.1
      | succ t ht ih => exact certificates.2 t ht (ih (by omega)) ((earlier t ht (by omega)).1)
    have state (t : ℕ) (ht : 43 ≤ t) (le : t ≤ cutoff) : band t ∧
        cell 782 t 11 4 = false ∧
        cell 782 t 12 5 = false ∧
        cell 782 t 11 6 = false ∧
        cell 782 t 2 0 = false ∧
        cell 782 t 2 1 = true ∧
        cell 782 t 2 2 = false ∧
        cell 782 t 3 1 = false ∧
        cell 782 t 3 2 = false ∧
        cell 782 t 3 3 = false ∧
        cell 782 t 4 1 = true ∧
        cell 782 t 4 2 = false ∧
        cell 782 t 4 3 = true ∧
        cell 782 t 5 2 = true ∧
        cell 782 t 5 3 = false ∧
        cell 782 t 5 5 = false ∧
        cell 782 t 6 2 = false ∧
        cell 782 t 6 3 = false ∧
        cell 782 t 6 4 = true ∧
        cell 782 t 6 5 = false ∧
        cell 782 t 7 1 = false ∧
        cell 782 t 7 2 = true ∧
        cell 782 t 7 3 = true ∧
        cell 782 t 7 4 = false ∧
        cell 782 t 7 5 = true ∧
        cell 782 t 8 1 = true ∧
        cell 782 t 8 2 = false ∧
        cell 782 t 8 3 = false ∧
        cell 782 t 8 4 = false ∧
        cell 782 t 8 5 = false ∧
        cell 782 t 8 6 = true ∧
        cell 782 t 8 7 = false ∧
        cell 782 t 8 8 = true ∧
        cell 782 t 9 1 = false ∧
        cell 782 t 9 2 = true ∧
        cell 782 t 9 3 = true ∧
        cell 782 t 9 4 = false ∧
        cell 782 t 9 6 = false ∧
        cell 782 t 9 7 = false ∧
        cell 782 t 9 8 = false ∧
        cell 782 t 9 9 = true ∧
        cell 782 t 10 1 = true ∧
        cell 782 t 10 2 = false ∧
        cell 782 t 10 3 = false ∧
        cell 782 t 10 4 = true ∧
        cell 782 t 10 5 = false ∧
        cell 782 t 10 6 = true ∧
        cell 782 t 10 7 = false ∧
        cell 782 t 10 8 = true ∧
        cell 782 t 10 9 = false ∧
        cell 782 t 11 5 = false ∧
        cell 782 t 11 7 = false ∧
        cell 782 t 11 8 = false ∧
        cell 782 t 11 9 = false ∧
        cell 782 t 11 10 = false ∧
        cell 782 t 11 11 = true ∧
        cell 782 t 12 4 = true ∧
        cell 782 t 12 6 = true ∧
        cell 782 t 12 7 = false ∧
        cell 782 t 12 8 = true ∧
        cell 782 t 12 9 = false ∧
        cell 782 t 12 10 = true ∧
        cell 782 t 12 11 = false ∧
        cell 782 t 12 12 = false := by
      induction t, ht using Nat.le_induction with
      | base =>
        refine ⟨init 43 (by decide) le_rfl, ?_⟩
        repeat' apply And.intro
        all_goals
          rw [← exact_grid 56 43 _ _ (by omega) (by omega)]
          unfold grid idx gate
          decide +kernel
      | succ t ht ih =>
        obtain ⟨bandT, h11_4, h12_5, h11_6, h2_0, h2_1, h2_2, h3_1, h3_2, h3_3, h4_1, h4_2, h4_3, h5_2, h5_3, h5_5, h6_2, h6_3, h6_4, h6_5, h7_1, h7_2, h7_3, h7_4, h7_5, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h9_1, h9_2, h9_3, h9_4, h9_6, h9_7, h9_8, h9_9, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9, h11_5, h11_7, h11_8, h11_9, h11_10, h11_11, h12_4, h12_6, h12_7, h12_8, h12_9, h12_10, h12_11, h12_12⟩ := ih (by omega)
        have h3_0 : cell 782 t 3 0 = false := bandT 3 (by decide) (by omega)
        have h4_0 : cell 782 t 4 0 = false := bandT 4 (by decide) (by omega)
        have h5_0 : cell 782 t 5 0 = false := bandT 5 (by decide) (by omega)
        have h6_0 : cell 782 t 6 0 = false := bandT 6 (by decide) (by omega)
        have h7_0 : cell 782 t 7 0 = false := bandT 7 (by decide) (by omega)
        have h8_0 : cell 782 t 8 0 = false := bandT 8 (by decide) (by omega)
        have h9_0 : cell 782 t 9 0 = false := bandT 9 (by decide) (by omega)
        have h10_0 : cell 782 t 10 0 = false := bandT 10 (by decide) (by omega)
        refine ⟨certificates.2 t (by omega) bandT h2_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- (11,4)
          rw [cell_succ]
          norm_num only
          rw [h11_4, h12_4, h10_4, h11_5]
          cases cell 782 t 11 3 <;> rfl
        · -- (12,5)
          rw [cell_succ]
          norm_num only
          rw [h12_5, h11_5, h12_6, h12_4]
          cases cell 782 t 13 5 <;> rfl
        · -- (11,6)
          rw [cell_succ]
          norm_num only
          rw [h11_6, h12_6, h10_6, h11_7, h11_5]
          rfl
        · -- (2,0)
          rw [cell_succ]
          norm_num only
          rw [cell_neg_j t 2 1, h2_0, h3_0, h2_1]
          cases cell 782 t 1 0 <;> rfl
        · -- (2,1)
          rw [cell_succ]
          norm_num only
          rw [h2_1, h3_1, h2_2, h2_0]
          cases cell 782 t 1 1 <;> rfl
        · -- (2,2)
          rw [cell_succ]
          norm_num only
          rw [cell_swap t 2 1, cell_swap t 3 2, h2_2, h3_2, h2_1]
          rfl
        · -- (3,1)
          rw [cell_succ]
          norm_num only
          rw [h3_1, h4_1, h2_1, h3_2, h3_0]
          rfl
        · -- (3,2)
          rw [cell_succ]
          norm_num only
          rw [h3_2, h4_2, h2_2, h3_3, h3_1]
          rfl
        · -- (3,3)
          rw [cell_succ]
          norm_num only
          rw [cell_swap t 3 2, cell_swap t 4 3, h3_3, h4_3, h3_2]
          rfl
        · -- (4,1)
          rw [cell_succ]
          norm_num only
          rw [h4_1, h3_1, h4_2, h4_0]
          cases cell 782 t 5 1 <;> rfl
        · -- (4,2)
          rw [cell_succ]
          norm_num only
          rw [h4_2, h5_2, h3_2, h4_3, h4_1]
          rfl
        · -- (4,3)
          rw [cell_succ]
          norm_num only
          rw [h4_3, h5_3, h3_3, h4_2]
          cases cell 782 t 4 4 <;> rfl
        · -- (5,2)
          rw [cell_succ]
          norm_num only
          rw [h5_2, h6_2, h4_2, h5_3]
          cases cell 782 t 5 1 <;> rfl
        · -- (5,3)
          rw [cell_succ]
          norm_num only
          rw [h5_3, h6_3, h4_3, h5_2]
          cases cell 782 t 5 4 <;> rfl
        · -- (5,5)
          rw [cell_succ]
          norm_num only
          rw [cell_swap t 5 4, cell_swap t 6 5, h5_5, h6_5]
          cases cell 782 t 5 4 <;> rfl
        · -- (6,2)
          rw [cell_succ]
          norm_num only
          rw [h6_2, h7_2, h5_2, h6_3]
          cases cell 782 t 6 1 <;> rfl
        · -- (6,3)
          rw [cell_succ]
          norm_num only
          rw [h6_3, h7_3, h5_3, h6_4, h6_2]
          rfl
        · -- (6,4)
          rw [cell_succ]
          norm_num only
          rw [h6_4, h7_4, h6_5, h6_3]
          cases cell 782 t 5 4 <;> rfl
        · -- (6,5)
          rw [cell_succ]
          norm_num only
          rw [h6_5, h7_5, h5_5, h6_4]
          cases cell 782 t 6 6 <;> rfl
        · -- (7,1)
          rw [cell_succ]
          norm_num only
          rw [h7_1, h8_1, h7_2, h7_0]
          cases cell 782 t 6 1 <;> rfl
        · -- (7,2)
          rw [cell_succ]
          norm_num only
          rw [h7_2, h8_2, h6_2, h7_3, h7_1]
          rfl
        · -- (7,3)
          rw [cell_succ]
          norm_num only
          rw [h7_3, h8_3, h6_3, h7_4, h7_2]
          rfl
        · -- (7,4)
          rw [cell_succ]
          norm_num only
          rw [h7_4, h8_4, h6_4, h7_5, h7_3]
          rfl
        · -- (7,5)
          rw [cell_succ]
          norm_num only
          rw [h7_5, h8_5, h6_5, h7_4]
          cases cell 782 t 7 6 <;> rfl
        · -- (8,1)
          rw [cell_succ]
          norm_num only
          rw [h8_1, h9_1, h7_1, h8_2, h8_0]
          rfl
        · -- (8,2)
          rw [cell_succ]
          norm_num only
          rw [h8_2, h9_2, h7_2, h8_3, h8_1]
          rfl
        · -- (8,3)
          rw [cell_succ]
          norm_num only
          rw [h8_3, h9_3, h7_3, h8_4, h8_2]
          rfl
        · -- (8,4)
          rw [cell_succ]
          norm_num only
          rw [h8_4, h9_4, h7_4, h8_5, h8_3]
          rfl
        · -- (8,5)
          rw [cell_succ]
          norm_num only
          rw [h8_5, h7_5, h8_6, h8_4]
          cases cell 782 t 9 5 <;> rfl
        · -- (8,6)
          rw [cell_succ]
          norm_num only
          rw [h8_6, h9_6, h8_7, h8_5]
          cases cell 782 t 7 6 <;> rfl
        · -- (8,7)
          rw [cell_succ]
          norm_num only
          rw [h8_7, h9_7, h8_8, h8_6]
          cases cell 782 t 7 7 <;> rfl
        · -- (8,8)
          rw [cell_succ]
          norm_num only
          rw [cell_swap t 8 7, cell_swap t 9 8, h8_8, h9_8, h8_7]
          rfl
        · -- (9,1)
          rw [cell_succ]
          norm_num only
          rw [h9_1, h10_1, h8_1, h9_2, h9_0]
          rfl
        · -- (9,2)
          rw [cell_succ]
          norm_num only
          rw [h9_2, h10_2, h8_2, h9_3, h9_1]
          rfl
        · -- (9,3)
          rw [cell_succ]
          norm_num only
          rw [h9_3, h10_3, h8_3, h9_4, h9_2]
          rfl
        · -- (9,4)
          rw [cell_succ]
          norm_num only
          rw [h9_4, h10_4, h8_4, h9_3]
          cases cell 782 t 9 5 <;> rfl
        · -- (9,6)
          rw [cell_succ]
          norm_num only
          rw [h9_6, h10_6, h8_6, h9_7]
          cases cell 782 t 9 5 <;> rfl
        · -- (9,7)
          rw [cell_succ]
          norm_num only
          rw [h9_7, h10_7, h8_7, h9_8, h9_6]
          rfl
        · -- (9,8)
          rw [cell_succ]
          norm_num only
          rw [h9_8, h10_8, h8_8, h9_9, h9_7]
          rfl
        · -- (9,9)
          rw [cell_succ]
          norm_num only
          rw [cell_swap t 9 8, cell_swap t 10 9, h9_9, h10_9, h9_8]
          rfl
        · -- (10,1)
          rw [cell_succ]
          norm_num only
          rw [h10_1, h9_1, h10_2, h10_0]
          cases cell 782 t 11 1 <;> rfl
        · -- (10,2)
          rw [cell_succ]
          norm_num only
          rw [h10_2, h9_2, h10_3, h10_1]
          cases cell 782 t 11 2 <;> rfl
        · -- (10,3)
          rw [cell_succ]
          norm_num only
          rw [h10_3, h9_3, h10_4, h10_2]
          cases cell 782 t 11 3 <;> rfl
        · -- (10,4)
          rw [cell_succ]
          norm_num only
          rw [h10_4, h11_4, h9_4, h10_5, h10_3]
          rfl
        · -- (10,5)
          rw [cell_succ]
          norm_num only
          rw [h10_5, h11_5, h10_6, h10_4]
          cases cell 782 t 9 5 <;> rfl
        · -- (10,6)
          rw [cell_succ]
          norm_num only
          rw [h10_6, h11_6, h9_6, h10_7, h10_5]
          rfl
        · -- (10,7)
          rw [cell_succ]
          norm_num only
          rw [h10_7, h11_7, h9_7, h10_8, h10_6]
          rfl
        · -- (10,8)
          rw [cell_succ]
          norm_num only
          rw [h10_8, h11_8, h9_8, h10_9, h10_7]
          rfl
        · -- (10,9)
          rw [cell_succ]
          norm_num only
          rw [h10_9, h11_9, h9_9, h10_8]
          cases cell 782 t 10 10 <;> rfl
        · -- (11,5)
          rw [cell_succ]
          norm_num only
          rw [h11_5, h12_5, h10_5, h11_6, h11_4]
          rfl
        · -- (11,7)
          rw [cell_succ]
          norm_num only
          rw [h11_7, h12_7, h10_7, h11_8, h11_6]
          rfl
        · -- (11,8)
          rw [cell_succ]
          norm_num only
          rw [h11_8, h12_8, h10_8, h11_9, h11_7]
          rfl
        · -- (11,9)
          rw [cell_succ]
          norm_num only
          rw [h11_9, h12_9, h10_9, h11_10, h11_8]
          rfl
        · -- (11,10)
          rw [cell_succ]
          norm_num only
          rw [h11_10, h12_10, h11_11, h11_9]
          cases cell 782 t 10 10 <;> rfl
        · -- (11,11)
          rw [cell_succ]
          norm_num only
          rw [cell_swap t 11 10, cell_swap t 12 11, h11_11, h12_11, h11_10]
          rfl
        · -- (12,4)
          by_cases hp : t % 2 = 1
          · rw [cell_succ]
            norm_num only
            rw [h12_4, h11_4, h12_5]
            rcases pin t ht (by omega) hp with h | h
            · rw [h]; cases cell 782 t 12 3 <;> rfl
            · rw [h]; cases cell 782 t 13 4 <;> rfl
          · exact (paired t 12 4 (by omega)).trans h12_4
        · -- (12,6)
          rw [cell_succ]
          norm_num only
          rw [h12_6, h11_6, h12_7, h12_5]
          cases cell 782 t 13 6 <;> rfl
        · -- (12,7)
          rw [cell_succ]
          norm_num only
          rw [h12_7, h11_7, h12_8, h12_6]
          cases cell 782 t 13 7 <;> rfl
        · -- (12,8)
          rw [cell_succ]
          norm_num only
          rw [h12_8, h11_8, h12_9, h12_7]
          cases cell 782 t 13 8 <;> rfl
        · -- (12,9)
          rw [cell_succ]
          norm_num only
          rw [h12_9, h11_9, h12_10, h12_8]
          cases cell 782 t 13 9 <;> rfl
        · -- (12,10)
          rw [cell_succ]
          norm_num only
          rw [h12_10, h11_10, h12_11, h12_9]
          cases cell 782 t 13 10 <;> rfl
        · -- (12,11)
          rw [cell_succ]
          norm_num only
          rw [h12_11, h11_11, h12_12, h12_10]
          cases cell 782 t 13 11 <;> rfl
        · -- (12,12)
          rw [cell_succ]
          norm_num only
          rw [cell_swap t 12 11, cell_swap t 13 12, h12_12, h12_11]
          cases cell 782 t 13 12 <;> rfl

    obtain ⟨bandT, h11_4, h12_5, h11_6, h2_0, h2_1, h2_2, h3_1, h3_2, h3_3, h4_1, h4_2, h4_3, h5_2, h5_3, h5_5, h6_2, h6_3, h6_4, h6_5, h7_1, h7_2, h7_3, h7_4, h7_5, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h9_1, h9_2, h9_3, h9_4, h9_6, h9_7, h9_8, h9_9, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9, h11_5, h11_7, h11_8, h11_9, h11_10, h11_11, h12_4, h12_6, h12_7, h12_8, h12_9, h12_10, h12_11, h12_12⟩ := state cutoff hc le_rfl
    refine ⟨h11_4,h12_5.trans h11_6.symm,h12_4, ?_⟩
    intro c
    have strip (t : ℕ) (ht : 258 ≤ t) (le : t ≤ cutoff) :
        cell 782 t 11 1 = true ∧
        cell 782 t 11 2 = false ∧
        cell 782 t 11 3 = true ∧
        cell 782 t 12 1 = false ∧
        cell 782 t 12 2 = true ∧
        cell 782 t 13 1 = true ∧
        cell 782 t 13 2 = false ∧
        cell 782 t 14 1 = true ∧
        cell 782 t 14 2 = false ∧
        cell 782 t 15 1 = false ∧
        cell 782 t 15 2 = true ∧
        cell 782 t 16 1 = true ∧
        cell 782 t 16 2 = false ∧
        cell 782 t 13 4 = false ∧
        cell 782 t 13 5 = true ∧
        cell 782 t 14 3 = true ∧
        cell 782 t 14 4 = false ∧
        cell 782 t 15 3 = false ∧
        cell 782 t 15 4 = true ∧
        cell 782 t 16 3 = false ∧
        cell 782 t 17 1 = false ∧
        cell 782 t 17 2 = true ∧
        cell 782 t 17 3 = false ∧
        cell 782 t 16 4 = false ∧
        cell 782 t 17 4 = true ∧
        cell 782 t 16 5 = true ∧
        cell 782 t 17 5 = false ∧
        cell 782 t 13 9 = false ∧
        cell 782 t 13 10 = true ∧
        cell 782 t 13 11 = false ∧
        cell 782 t 14 6 = true ∧
        cell 782 t 14 7 = false ∧
        cell 782 t 14 8 = false ∧
        cell 782 t 14 9 = true ∧
        cell 782 t 14 10 = false ∧
        cell 782 t 14 11 = true ∧
        cell 782 t 15 5 = false ∧
        cell 782 t 15 6 = false ∧
        cell 782 t 15 7 = true ∧
        cell 782 t 15 8 = true ∧
        cell 782 t 15 9 = false ∧
        cell 782 t 15 10 = false ∧
        cell 782 t 15 11 = false ∧
        cell 782 t 15 12 = true ∧
        cell 782 t 15 13 = false ∧
        cell 782 t 15 14 = true ∧
        cell 782 t 15 15 = false ∧
        cell 782 t 16 6 = true ∧
        cell 782 t 16 7 = false ∧
        cell 782 t 16 8 = false ∧
        cell 782 t 16 9 = true ∧
        cell 782 t 16 10 = false ∧
        cell 782 t 16 11 = false ∧
        cell 782 t 16 12 = false ∧
        cell 782 t 16 13 = false ∧
        cell 782 t 16 14 = false ∧
        cell 782 t 16 15 = false ∧
        cell 782 t 16 16 = false ∧
        cell 782 t 17 6 = false ∧
        cell 782 t 17 7 = true ∧
        cell 782 t 17 8 = false ∧
        cell 782 t 17 9 = false ∧
        cell 782 t 17 10 = true ∧
        cell 782 t 17 11 = false ∧
        cell 782 t 17 12 = true ∧
        cell 782 t 17 13 = false ∧
        cell 782 t 17 14 = true ∧
        cell 782 t 17 15 = false ∧
        cell 782 t 17 16 = true ∧
        ¬ (cell 782 t 13 6 = true ∧ cell 782 t 14 5 = true) := by
      induction t, ht using Nat.le_induction with
      | base =>
        repeat' apply And.intro
        all_goals
          try
            rw [← exact_grid 276 258 13 6 (by omega) (by omega), ← exact_grid 276 258 14 5 (by omega) (by omega)]
            decide +kernel
        all_goals
          rw [← exact_grid 276 258 _ _ (by omega) (by omega)]
          unfold grid idx gate
          decide +kernel
      | succ t ht ih =>
        obtain ⟨q11_1,q11_2,q11_3,q12_1,q12_2,q13_1,q13_2,q14_1,q14_2,q15_1,q15_2,q16_1,q16_2,q13_4,q13_5,q14_3,q14_4,q15_3,q15_4,q16_3,q17_1,q17_2,q17_3,q16_4,q17_4,q16_5,q17_5,q13_9,q13_10,q13_11,q14_6,q14_7,q14_8,q14_9,q14_10,q14_11,q15_5,q15_6,q15_7,q15_8,q15_9,q15_10,q15_11,q15_12,q15_13,q15_14,q15_15,q16_6,q16_7,q16_8,q16_9,q16_10,q16_11,q16_12,q16_13,q16_14,q16_15,q16_16,q17_6,q17_7,q17_8,q17_9,q17_10,q17_11,q17_12,q17_13,q17_14,q17_15,q17_16,mix⟩ := ih (by omega)
        obtain ⟨bandT, h11_4, h12_5, h11_6, h2_0, h2_1, h2_2, h3_1, h3_2, h3_3, h4_1, h4_2, h4_3, h5_2, h5_3, h5_5, h6_2, h6_3, h6_4, h6_5, h7_1, h7_2, h7_3, h7_4, h7_5, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h9_1, h9_2, h9_3, h9_4, h9_6, h9_7, h9_8, h9_9, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9, h11_5, h11_7, h11_8, h11_9, h11_10, h11_11, h12_4, h12_6, h12_7, h12_8, h12_9, h12_10, h12_11, h12_12⟩ := state t (by omega) (by omega)
        have z11_0 : cell 782 t 11 0 = false := bandT 11 (by decide) (by omega)
        have z12_0 : cell 782 t 12 0 = false := bandT 12 (by decide) (by omega)
        have z13_0 : cell 782 t 13 0 = false := bandT 13 (by decide) (by omega)
        have z14_0 : cell 782 t 14 0 = false := bandT 14 (by decide) (by omega)
        have z15_0 : cell 782 t 15 0 = false := bandT 15 (by decide) (by omega)
        have z16_0 : cell 782 t 16 0 = false := bandT 16 (by decide) (by omega)
        have z17_0 : cell 782 t 17 0 = false := bandT 17 (by decide) (by omega)
        refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
        · rw [cell_succ]
          norm_num only
          rw [q11_1,q12_1,h10_1,q11_2,z11_0]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q11_2,q12_2,h10_2,q11_3,q11_1]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q11_3,h10_3,h11_4,q11_2]
          cases cell 782 t 12 3 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q12_1,q13_1,q11_1,q12_2,z12_0]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q12_2,q13_2,q11_2,q12_1]
          cases cell 782 t 12 3 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q13_1,q14_1,q12_1,q13_2,z13_0]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q13_2,q14_2,q12_2,q13_1]
          cases cell 782 t 13 3 <;> rfl
        · by_cases p : t%2 = 1
          · exact (paired t 14 1 (by omega)).trans q14_1
          have ext := q15_1
          rw [cell_succ]
          norm_num only
          rw [q14_1,ext,q13_1,q14_2,z14_0]
          rfl
        · by_cases p : t%2 = 0
          · exact (paired t 14 2 (by omega)).trans q14_2
          have ext := q14_3
          rw [cell_succ]
          norm_num only
          rw [q14_2,q13_2,ext,q14_1]
          cases cell 782 t 15 2 <;> rfl

        · rw [cell_succ]
          norm_num only
          rw [q15_1,q16_1,q14_1,q15_2,z15_0]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_2,q16_2,q14_2,q15_1]
          cases cell 782 t 15 3 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_1,q15_1,q16_2,z16_0]
          cases cell 782 t 17 1 <;> rfl
        · by_cases p : t%2 = 0
          · exact (paired t 16 2 (by omega)).trans q16_2
          rw [cell_succ]
          norm_num only
          rw [q16_2,q15_2,q16_1]
          rw [q16_3]
          cases cell 782 t 17 2 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q13_4,q14_4,h12_4,q13_5]
          cases cell 782 t 13 3 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q13_5,h12_5,q13_4]
          revert mix
          generalize cell 782 t 13 6 = a
          generalize cell 782 t 14 5 = b
          revert a b
          decide +kernel
        · rw [cell_succ]
          norm_num only
          rw [q14_3,q15_3,q14_4,q14_2]
          cases cell 782 t 13 3 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q14_4,q15_4,q13_4,q14_3]
          cases cell 782 t 14 5 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_3,q16_3,q14_3,q15_4,q15_2]
          rfl
        · by_cases p : t%2 = 1
          · exact (paired t 15 4 (by omega)).trans q15_4
          rw [cell_succ]
          norm_num only
          rw [q15_4,q14_4,q15_3]
          rw [q16_4]
          cases cell 782 t 15 5 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_3,q15_3,q16_2,q17_3,q16_4]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_1,q16_1,q17_2,z17_0]
          cases cell 782 t 18 1 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_2,q17_1,q17_3,q16_2]
          cases cell 782 t 18 2 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_3,q17_2,q17_4,q16_3]
          cases cell 782 t 18 3 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_4,q15_4,q16_3,q17_4]
          cases cell 782 t 16 5 <;> rfl
        · by_cases p : t%2 = 1
          · exact (paired t 17 4 (by omega)).trans q17_4
          rw [cell_succ]
          norm_num only
          rw [q17_4,q16_4,q17_3]
          rw [q17_5]
          cases cell 782 t 18 4 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_5,q17_5,q15_5,q16_6,q16_4]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_5,q16_5,q17_6,q17_4]
          cases cell 782 t 18 5 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q13_9,q14_9,h12_9,q13_10]
          cases cell 782 t 13 8 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q13_10,q14_10,h12_10,q13_11,q13_9]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q13_11,q14_11,h12_11,q13_10]
          cases cell 782 t 13 12 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q14_6,q15_6,q14_7]
          revert mix
          generalize cell 782 t 13 6 = u0
          generalize cell 782 t 14 5 = u1
          revert u0 u1
          decide +kernel
        · rw [cell_succ]
          norm_num only
          rw [q14_7,q15_7,q14_8,q14_6]
          cases cell 782 t 13 7 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q14_8,q15_8,q14_9,q14_7]
          cases cell 782 t 13 8 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q14_9,q15_9,q13_9,q14_10,q14_8]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q14_10,q15_10,q13_10,q14_11,q14_9]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q14_11,q15_11,q13_11,q14_10]
          cases cell 782 t 14 12 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_5,q16_5,q15_6,q15_4]
          cases cell 782 t 14 5 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_6,q16_6,q14_6,q15_7,q15_5]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_7,q16_7,q14_7,q15_8,q15_6]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_8,q16_8,q14_8,q15_9,q15_7]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_9,q16_9,q14_9,q15_10,q15_8]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_10,q16_10,q14_10,q15_11,q15_9]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_11,q16_11,q14_11,q15_12,q15_10]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_12,q16_12,q15_13,q15_11]
          cases cell 782 t 14 12 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_13,q16_13,q15_14,q15_12]
          cases cell 782 t 14 13 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q15_14,q16_14,q15_15,q15_13]
          cases cell 782 t 14 14 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [← cell_swap t 14 15,← cell_swap t 15 16]
          rw [q15_15,q16_15,q15_14]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_6,q17_6,q15_6,q16_7,q16_5]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_7,q17_7,q15_7,q16_8,q16_6]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_8,q17_8,q15_8,q16_9,q16_7]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_9,q17_9,q15_9,q16_10,q16_8]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_10,q17_10,q15_10,q16_11,q16_9]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_11,q17_11,q15_11,q16_12,q16_10]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_12,q17_12,q15_12,q16_13,q16_11]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_13,q17_13,q15_13,q16_14,q16_12]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_14,q17_14,q15_14,q16_15,q16_13]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q16_15,q17_15,q15_15,q16_16,q16_14]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [← cell_swap t 15 16,← cell_swap t 16 17]
          rw [q16_16,q17_16,q16_15]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_6,q16_6,q17_7,q17_5]
          cases cell 782 t 18 6 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_7,q16_7,q17_8,q17_6]
          cases cell 782 t 18 7 <;> rfl
        · by_cases p : t%2 = 1
          · exact (paired t 17 8 (by omega)).trans q17_8
          obtain ⟨q17_17,q18_8⟩ := off t (by omega) ht (by omega)
          rw [cell_succ]
          norm_num only
          rw [q17_8,q18_8,q16_8,q17_9,q17_7]
          rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_9,q16_9,q17_10,q17_8]
          cases cell 782 t 18 9 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_10,q16_10,q17_11,q17_9]
          cases cell 782 t 18 10 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_11,q16_11,q17_12,q17_10]
          cases cell 782 t 18 11 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_12,q16_12,q17_13,q17_11]
          cases cell 782 t 18 12 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_13,q16_13,q17_14,q17_12]
          cases cell 782 t 18 13 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_14,q16_14,q17_15,q17_13]
          cases cell 782 t 18 14 <;> rfl
        · rw [cell_succ]
          norm_num only
          rw [q17_15,q16_15,q17_16,q17_14]
          cases cell 782 t 18 15 <;> rfl
        · by_cases p : t%2 = 1
          · exact (paired t 17 16 (by omega)).trans q17_16
          obtain ⟨q17_17,q18_8⟩ := off t (by omega) ht (by omega)
          rw [cell_succ]
          norm_num only
          rw [q17_16,q16_16,q17_17,q17_15]
          cases cell 782 t 18 16 <;> rfl
        · rw [cell_succ,cell_succ]
          norm_num only
          rw [h12_6,q13_5,q14_4]
          generalize cell 782 t 13 6 = a
          generalize cell 782 t 14 5 = b
          generalize cell 782 t 14 6 = c
          generalize cell 782 t 13 7 = d
          generalize cell 782 t 15 5 = e
          revert a b c d e
          decide +kernel
    have r := strip cutoff c le_rfl
    exact ⟨r.2.2.1,r.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  let test (t : ℕ) : Bool := !(decide (43 ≤ t ∧ t%2 = 1)) ||
    (!(grid 270 t).testBit (idx 270 13 4) || !(grid 270 t).testBit (idx 270 12 3))
  let clearRing : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true
    (fun t old => old && test (t+1))
  have step (t : ℕ) : clearRing (t+1) = (clearRing t && test (t+1)) := rfl
  have ok : clearRing 257 = true := by
    unfold clearRing test grid idx gate
    decide +kernel
  have early (s : ℕ) (lo : 43 ≤ s) (hi : s < 258) (hp : s%2 = 1) :
      cell 782 s 13 4 = false ∨ cell 782 s 12 3 = false := by
    suffices ∀ t : ℕ, s ≤ t → clearRing t = true → clearRing s = true by
      have h := this 257 (by omega) ok
      cases s with
      | zero => omega
      | succ s =>
        rw [step, Bool.and_eq_true] at h
        have q := h.2
        simp [test, lo, hp, exact_grid 270 (s+1) 13 4 (by omega) (by omega),
          exact_grid 270 (s+1) 12 3 (by omega) (by omega)] at q
        exact q
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact id
    | succ t ht ih =>
      rw [step, Bool.and_eq_true]
      exact fun h => ih h.1
  have pin (t : ℕ) : t ≤ limit → 43 ≤ t → t%2 = 1 →
      cell 782 t 13 4 = false ∨ cell 782 t 12 3 = false := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro bound ht hp
      by_cases he : t < 258
      · exact early t ht he hp
      cases t with
      | zero => omega
      | succ t =>
        have w := through t (by omega) (fun s hs le => ih s (by omega) (by omega) hs) (by omega)
        have h0 := (w.2.2.2 (by omega)).1
        have h1 : ¬ (cell 782 t 13 3 = true ∧ cell 782 t 14 4 = true) := by
          rintro ⟨_,b⟩
          exact Bool.noConfusion (((w.2.2.2 (by omega)).2.2.2.1).symm.trans b)
        rw [cell_succ,cell_succ]
        norm_num only
        rw [w.2.2.1]
        revert h0 h1
        generalize cell 782 t 13 4 = a
        generalize cell 782 t 12 3 = b
        generalize cell 782 t 13 3 = c
        generalize cell 782 t 14 4 = d
        generalize cell 782 t 13 5 = e
        generalize cell 782 t 11 3 = f
        generalize cell 782 t 12 2 = g
        revert a b c d e f g
        intro a b c d e f g
        cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases a <;> cases b <;> decide +kernel

  constructor
  · intro t bound ht
    exact ((through t (by omega) (fun a b lt => pin a (by omega) b) (by omega)).2.2.2 ht).2
  · intro ht hp
    by_cases h : limit < 43
    · exact (earlier limit (by omega) h).2 ht hp
    have w := through limit le_rfl (fun a b lt => pin a (by omega) b) (by omega)
    exact ⟨w.1,w.2.1⟩




end

set_option maxHeartbeats 8500000 in
private theorem interior (protect : ∀ t : ℕ, 29 ≤ t → cell 782 t 11 5 = false →
    cell 782 t 10 5 = false → cell 782 (t+1) 11 5 = false) :
    (∀ t, 22 ≤ t → cell 782 t 2 0 = false) ∧ (∀ t, 29 ≤ t → cell 782 t 2 1 = true) := by
  let band (t : ℕ) := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
  have init (t : ℕ) (ht : 22 ≤ t) (hu : t ≤ 29) : band t := by
    induction t, ht using Nat.le_induction with
    | base => exact certificates.1
    | succ t ht ih => exact certificates.2 t ht (ih (by omega)) (earlyStates.2.2.2.1 t ht (by omega))
  have state (t : ℕ) (ht : 29 ≤ t) : band t ∧
      cell 782 t 2 0 = false ∧
      cell 782 t 2 1 = true ∧
      cell 782 t 2 2 = false ∧
      cell 782 t 3 1 = false ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 3 3 = false ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 4 2 = false ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 5 1 = false ∧
      cell 782 t 5 2 = true ∧
      cell 782 t 5 3 = false ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 6 2 = false ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 6 5 = false ∧
      cell 782 t 6 6 = true ∧
      cell 782 t 7 1 = false ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 7 3 = true ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 7 6 = false ∧
      cell 782 t 7 7 = false ∧
      cell 782 t 8 1 = true ∧
      cell 782 t 8 2 = false ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 8 6 = true ∧
      cell 782 t 8 7 = false ∧
      cell 782 t 8 8 = true ∧
      cell 782 t 9 1 = false ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 9 3 = true ∧
      cell 782 t 9 4 = false ∧
      cell 782 t 9 5 = true ∧
      cell 782 t 9 6 = false ∧
      cell 782 t 9 7 = false ∧
      cell 782 t 9 8 = false ∧
      cell 782 t 9 9 = true ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 10 2 = false ∧
      cell 782 t 10 3 = false ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 10 5 = false ∧
      cell 782 t 10 6 = true ∧
      cell 782 t 10 7 = false ∧
      cell 782 t 10 8 = true ∧
      cell 782 t 10 9 = false ∧
      cell 782 t 10 10 = false ∧
      cell 782 t 11 5 = false := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨init 29 (by decide) le_rfl, earlyStates.2.2.2.2⟩
    | succ t ht ih =>
      obtain ⟨bandT, h2_0, h2_1, h2_2, h3_1, h3_2, h3_3, h4_1, h4_2, h4_3, h5_1, h5_2, h5_3, h5_5, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h9_1, h9_2, h9_3, h9_4, h9_5, h9_6, h9_7, h9_8, h9_9, h10_1, h10_2, h10_3, h10_4, h10_5, h10_6, h10_7, h10_8, h10_9, h10_10, h11_5⟩ := ih
      have h3_0 : cell 782 t 3 0 = false := bandT 3 (by decide) (by omega)
      have h4_0 : cell 782 t 4 0 = false := bandT 4 (by decide) (by omega)
      have h5_0 : cell 782 t 5 0 = false := bandT 5 (by decide) (by omega)
      have h6_0 : cell 782 t 6 0 = false := bandT 6 (by decide) (by omega)
      have h7_0 : cell 782 t 7 0 = false := bandT 7 (by decide) (by omega)
      have h8_0 : cell 782 t 8 0 = false := bandT 8 (by decide) (by omega)
      have h9_0 : cell 782 t 9 0 = false := bandT 9 (by decide) (by omega)
      have h10_0 : cell 782 t 10 0 = false := bandT 10 (by decide) (by omega)
      refine ⟨certificates.2 t (by omega) bandT h2_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (2,0)
        rw [cell_succ]
        norm_num only
        rw [cell_neg_j t 2 1, h2_0, h3_0, h2_1]
        cases cell 782 t 1 0 <;> rfl
      · -- (2,1)
        rw [cell_succ]
        norm_num only
        rw [h2_1, h3_1, h2_2, h2_0]
        cases cell 782 t 1 1 <;> rfl
      · -- (2,2)
        rw [cell_succ]
        norm_num only
        rw [cell_swap t 2 1, cell_swap t 3 2, h2_2, h3_2, h2_1]
        rfl
      · -- (3,1)
        rw [cell_succ]
        norm_num only
        rw [h3_1, h4_1, h2_1, h3_2, h3_0]
        rfl
      · -- (3,2)
        rw [cell_succ]
        norm_num only
        rw [h3_2, h4_2, h2_2, h3_3, h3_1]
        rfl
      · -- (3,3)
        rw [cell_succ]
        norm_num only
        rw [cell_swap t 3 2, cell_swap t 4 3, h3_3, h4_3, h3_2]
        rfl
      · -- (4,1)
        rw [cell_succ]
        norm_num only
        rw [h4_1, h5_1, h3_1, h4_2, h4_0]
        rfl
      · -- (4,2)
        rw [cell_succ]
        norm_num only
        rw [h4_2, h5_2, h3_2, h4_3, h4_1]
        rfl
      · -- (4,3)
        rw [cell_succ]
        norm_num only
        rw [h4_3, h5_3, h3_3, h4_2]
        cases cell 782 t 4 4 <;> rfl
      · -- (5,1)
        rw [cell_succ]
        norm_num only
        rw [h5_1, h6_1, h4_1, h5_2, h5_0]
        rfl
      · -- (5,2)
        rw [cell_succ]
        norm_num only
        rw [h5_2, h6_2, h4_2, h5_3, h5_1]
        rfl
      · -- (5,3)
        rw [cell_succ]
        norm_num only
        rw [h5_3, h6_3, h4_3, h5_2]
        cases cell 782 t 5 4 <;> rfl
      · -- (5,5)
        rw [cell_succ]
        norm_num only
        rw [cell_swap t 5 4, cell_swap t 6 5, h5_5, h6_5]
        cases cell 782 t 5 4 <;> rfl
      · -- (6,1)
        rw [cell_succ]
        norm_num only
        rw [h6_1, h7_1, h5_1, h6_2, h6_0]
        rfl
      · -- (6,2)
        rw [cell_succ]
        norm_num only
        rw [h6_2, h7_2, h5_2, h6_3, h6_1]
        rfl
      · -- (6,3)
        rw [cell_succ]
        norm_num only
        rw [h6_3, h7_3, h5_3, h6_4, h6_2]
        rfl
      · -- (6,4)
        rw [cell_succ]
        norm_num only
        rw [h6_4, h7_4, h6_5, h6_3]
        cases cell 782 t 5 4 <;> rfl
      · -- (6,5)
        rw [cell_succ]
        norm_num only
        rw [h6_5, h7_5, h5_5, h6_6, h6_4]
        rfl
      · -- (6,6)
        rw [cell_succ]
        norm_num only
        rw [cell_swap t 6 5, cell_swap t 7 6, h6_6, h7_6, h6_5]
        rfl
      · -- (7,1)
        rw [cell_succ]
        norm_num only
        rw [h7_1, h8_1, h6_1, h7_2, h7_0]
        rfl
      · -- (7,2)
        rw [cell_succ]
        norm_num only
        rw [h7_2, h8_2, h6_2, h7_3, h7_1]
        rfl
      · -- (7,3)
        rw [cell_succ]
        norm_num only
        rw [h7_3, h8_3, h6_3, h7_4, h7_2]
        rfl
      · -- (7,4)
        rw [cell_succ]
        norm_num only
        rw [h7_4, h8_4, h6_4, h7_5, h7_3]
        rfl
      · -- (7,5)
        rw [cell_succ]
        norm_num only
        rw [h7_5, h8_5, h6_5, h7_6, h7_4]
        rfl
      · -- (7,6)
        rw [cell_succ]
        norm_num only
        rw [h7_6, h8_6, h6_6, h7_7, h7_5]
        rfl
      · -- (7,7)
        rw [cell_succ]
        norm_num only
        rw [cell_swap t 7 6, cell_swap t 8 7, h7_7, h8_7, h7_6]
        rfl
      · -- (8,1)
        rw [cell_succ]
        norm_num only
        rw [h8_1, h9_1, h7_1, h8_2, h8_0]
        rfl
      · -- (8,2)
        rw [cell_succ]
        norm_num only
        rw [h8_2, h9_2, h7_2, h8_3, h8_1]
        rfl
      · -- (8,3)
        rw [cell_succ]
        norm_num only
        rw [h8_3, h9_3, h7_3, h8_4, h8_2]
        rfl
      · -- (8,4)
        rw [cell_succ]
        norm_num only
        rw [h8_4, h9_4, h7_4, h8_5, h8_3]
        rfl
      · -- (8,5)
        rw [cell_succ]
        norm_num only
        rw [h8_5, h9_5, h7_5, h8_6, h8_4]
        rfl
      · -- (8,6)
        rw [cell_succ]
        norm_num only
        rw [h8_6, h9_6, h7_6, h8_7, h8_5]
        rfl
      · -- (8,7)
        rw [cell_succ]
        norm_num only
        rw [h8_7, h9_7, h7_7, h8_8, h8_6]
        rfl
      · -- (8,8)
        rw [cell_succ]
        norm_num only
        rw [cell_swap t 8 7, cell_swap t 9 8, h8_8, h9_8, h8_7]
        rfl
      · -- (9,1)
        rw [cell_succ]
        norm_num only
        rw [h9_1, h10_1, h8_1, h9_2, h9_0]
        rfl
      · -- (9,2)
        rw [cell_succ]
        norm_num only
        rw [h9_2, h10_2, h8_2, h9_3, h9_1]
        rfl
      · -- (9,3)
        rw [cell_succ]
        norm_num only
        rw [h9_3, h10_3, h8_3, h9_4, h9_2]
        rfl
      · -- (9,4)
        rw [cell_succ]
        norm_num only
        rw [h9_4, h10_4, h8_4, h9_5, h9_3]
        rfl
      · -- (9,5)
        rw [cell_succ]
        norm_num only
        rw [h9_5, h10_5, h8_5, h9_6, h9_4]
        rfl
      · -- (9,6)
        rw [cell_succ]
        norm_num only
        rw [h9_6, h10_6, h8_6, h9_7, h9_5]
        rfl
      · -- (9,7)
        rw [cell_succ]
        norm_num only
        rw [h9_7, h10_7, h8_7, h9_8, h9_6]
        rfl
      · -- (9,8)
        rw [cell_succ]
        norm_num only
        rw [h9_8, h10_8, h8_8, h9_9, h9_7]
        rfl
      · -- (9,9)
        rw [cell_succ]
        norm_num only
        rw [cell_swap t 9 8, cell_swap t 10 9, h9_9, h10_9, h9_8]
        rfl
      · -- (10,1)
        rw [cell_succ]
        norm_num only
        rw [h10_1, h9_1, h10_2, h10_0]
        cases cell 782 t 11 1 <;> rfl
      · -- (10,2)
        rw [cell_succ]
        norm_num only
        rw [h10_2, h9_2, h10_3, h10_1]
        cases cell 782 t 11 2 <;> rfl
      · -- (10,3)
        rw [cell_succ]
        norm_num only
        rw [h10_3, h9_3, h10_4, h10_2]
        cases cell 782 t 11 3 <;> rfl
      · -- (10,4)
        rw [cell_succ]
        norm_num only
        rw [h10_4, h9_4, h10_5, h10_3]
        cases cell 782 t 11 4 <;> rfl
      · -- (10,5)
        rw [cell_succ]
        norm_num only
        rw [h10_5, h11_5, h9_5, h10_6, h10_4]
        rfl
      · -- (10,6)
        rw [cell_succ]
        norm_num only
        rw [h10_6, h9_6, h10_7, h10_5]
        cases cell 782 t 11 6 <;> rfl
      · -- (10,7)
        rw [cell_succ]
        norm_num only
        rw [h10_7, h9_7, h10_8, h10_6]
        cases cell 782 t 11 7 <;> rfl
      · -- (10,8)
        rw [cell_succ]
        norm_num only
        rw [h10_8, h9_8, h10_9, h10_7]
        cases cell 782 t 11 8 <;> rfl
      · -- (10,9)
        rw [cell_succ]
        norm_num only
        rw [h10_9, h9_9, h10_10, h10_8]
        cases cell 782 t 11 9 <;> rfl
      · -- (10,10)
        rw [cell_succ]
        norm_num only
        rw [cell_swap t 10 9, cell_swap t 11 10, h10_10, h10_9]
        cases cell 782 t 11 10 <;> rfl
      · exact protect t ht h11_5 h10_5


  constructor
  · intro t ht
    by_cases early : t < 29
    · exact earlyStates.2.2.2.1 t ht early
    exact (state t (by omega)).2.1
  · intro t ht
    exact (state t ht).2.2.1

section
private def gate (x a b c d : ℕ) : ℕ :=
  let any := a ||| b ||| c ||| d
  let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
  (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
private theorem bit_gate (x a b c d k : ℕ) :
    (gate x a b c d).testBit k = (782 : ℕ).testBit
      ((x.testBit k).toNat + 2*((a.testBit k).toNat + (b.testBit k).toNat +
       (c.testBit k).toNat + (d.testBit k).toNat)) := by
  simp only [gate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  generalize x.testBit k = p
  generalize a.testBit k = q
  generalize b.testBit k = r
  generalize c.testBit k = s
  generalize d.testBit k = t
  revert p q r s t
  decide +kernel

private def idx (n : ℕ) (i j : ℤ) := (n+i).toNat + (n+j).toNat * (2*n+1)
private def grid (n : ℕ) : ℕ → ℕ
  | 0 => 1 <<< idx n 0 0
  | t+1 =>
    let x := grid n t
    gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1))

private theorem exact_grid (n t : ℕ) (i j : ℤ)
    (hi : - (n : ℤ) + t ≤ i ∧ i + t ≤ n)
    (hj : - (n : ℤ) + t ≤ j ∧ j + t ≤ n) :
    (grid n t).testBit (idx n i j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    rw [grid, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, cell]
    congr 1
    apply propext
    unfold idx
    have h : (n+i).toNat ≤ 2*n := by omega
    constructor
    · intro e
      have eq : (n+j).toNat = (n+(0:ℤ)).toNat := by
        rcases lt_trichotomy (n+j).toNat (n+(0:ℤ)).toNat with l|l|l
        · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
          rw [Nat.succ_mul] at this
          omega
        · exact l
        · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
          rw [Nat.succ_mul] at this
          omega
      rw [eq] at e
      omega
    · rintro ⟨rfl,rfl⟩
      rfl
  | succ t ih =>
    have v : (n+j).toNat = (n+(j-1)).toNat + 1 := by omega
    have w : (n+(j+1)).toNat = (n+j).toNat + 1 := by omega
    have e : idx n i j = idx n i (j-1) + (2*n+1) := by
      unfold idx
      rw [v, Nat.add_mul, one_mul, add_assoc]
    have f : 2*n+1 + idx n i j = idx n i (j+1) := by
      unfold idx
      rw [w, Nat.add_mul, one_mul]
      omega
    have g : 1 + idx n i j = idx n (i+1) j := by unfold idx; omega
    have h : idx n i j = idx n (i-1) j + 1 := by unfold idx; omega
    rw [grid]
    rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, g, f,
      decide_eq_true (show idx n i j ≥ 1 by omega),
      decide_eq_true (show idx n i j ≥ 2*n+1 by omega),
      show idx n i j - 1 = idx n (i-1) j by omega,
      show idx n i j - (2*n+1) = idx n i (j-1) by omega,
      Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
      ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
      ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega), cell]



private def Core (t : ℕ) : Prop :=
  cell 782 t 17 17 = false ∧ cell 782 t 18 17 = false ∧
  cell 782 t 18 18 = true ∧ cell 782 t 19 18 = false ∧ cell 782 t 19 19 = false

private def Guard (t : ℕ) : Prop :=
  cell 782 t 19 17 = true ∨ (cell 782 t 18 16 = true ∧ cell 782 t 20 18 = true)

private theorem initial : Core 258 := by
  unfold Core
  repeat' apply And.intro
  all_goals
    rw [← exact_grid 277 258 _ _ (by omega) (by omega)]
    decide +kernel

private theorem advance (t : ℕ) (h : Core t) : Core (t+1) ↔ Guard t := by
  obtain ⟨a,b,c,e,f⟩ := h
  unfold Core Guard
  rw [cell_succ,cell_succ,cell_succ,cell_succ,cell_succ]
  norm_num only
  rw [cell_swap t 18 17,cell_swap t 17 16,cell_swap t 19 18,cell_swap t 20 19,a,b,c,e,f]
  generalize cell 782 t 17 16 = w
  generalize cell 782 t 19 17 = x
  generalize cell 782 t 18 16 = y
  generalize cell 782 t 20 18 = z
  generalize cell 782 t 20 19 = v
  revert w x y z v
  decide +kernel

private theorem step (t : ℕ) (h : Core t) : Core (t+1) ↔ (t%2=0 → Guard t) := by
  by_cases p : t%2=0
  · simp [p,advance t h]
  refine ⟨fun _ e => False.elim (p e), fun _ => ?_⟩
  obtain ⟨a,b,c,e,f⟩ := h
  refine ⟨?_,(paired t 18 17 (by omega)).trans b,?_,(paired t 19 18 (by omega)).trans e,?_⟩
  all_goals rw [cell_succ]; norm_num only
  · rw [cell_swap t 18 17,cell_swap t 17 16,a,b]
    cases cell 782 t 17 16 <;> rfl
  · rw [cell_swap t 19 18,cell_swap t 18 17,b,c,e]
    rfl
  · rw [cell_swap t 20 19,cell_swap t 19 18,e,f]
    cases cell 782 t 20 19 <;> rfl

private theorem exact_guard : (∀ t, 258 ≤ t → Core t) ↔
    ∀ t, 258 ≤ t → t%2=0 → Guard t := by
  constructor
  · exact fun h t ht => (step t (h t ht)).mp (h _ (by omega))
  intro h t ht
  induction t, ht using Nat.le_induction with
  | base => exact initial
  | succ t ht ih => exact (step t ih).mpr (h t ht)

private theorem dark (h : ∀ t, 258 ≤ t → t%2=0 → Guard t) (t : ℕ) (ht : 258 ≤ t) :
    cell 782 t 17 17 = false := (exact_guard.mpr h t ht).1

private def Alternates (t : ℕ) :=
  cell 782 t 19 9 = cell 782 t 17 7 ∧
  cell 782 t 19 7 = cell 782 t 17 9 ∧
  cell 782 t 19 9 ≠ cell 782 t 19 7

private theorem hold (t : ℕ) (p : t%2=0) (m : cell 782 t 18 8 = true)
    (h : Alternates t) : cell 782 (t+2) 18 8 = true := by
  obtain ⟨a,b,c⟩ := h
  rw [cell_succ,paired t 18 8 (by omega),m]
  norm_num only
  rw [cell_succ,cell_succ,cell_succ,cell_succ]
  norm_num only
  rw [m,← a,← b]
  clear a b
  generalize cell 782 t 19 8 = i
  generalize cell 782 t 17 8 = j
  generalize cell 782 t 18 9 = k
  generalize cell 782 t 18 7 = l
  generalize cell 782 t 20 8 = u
  generalize cell 782 t 16 8 = v
  generalize cell 782 t 18 10 = w
  generalize cell 782 t 18 6 = x
  generalize cell 782 t 19 9 = r at *
  generalize cell 782 t 19 7 = s at *
  revert c
  revert r s i j k l u v w x
  decide +kernel

private theorem diagonal (h : ∀ t, 258 ≤ t → t%2=0 → Alternates t)
    (t : ℕ) (ht : 258 ≤ t) (p : t%2=0) : cell 782 t 18 8 = true := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases e : t = 258
    · subst t
      rw [← exact_grid 277 258 _ _ (by omega) (by omega)]
      decide +kernel
    have q := hold (t-2) (by omega) (ih _ (by omega) (by omega) (by omega))
      (h _ (by omega) (by omega))
    rwa [show t-2+2=t by omega] at q

private theorem early (t : ℕ) (l : 22 ≤ t) (h : t < 29) : cell 782 t 2 1 = true := by
  rw [← exact_grid 32 t 2 1 (by omega) (by omega)]
  interval_cases t <;> decide +kernel
end

theorem main : H1 → H2 → OMA.R_oeis_a284025_R1.H1 := by
  intro flank ring
  have protect : ∀ t : ℕ, 29 ≤ t → cell 782 t 11 5 = false →
      cell 782 t 10 5 = false → cell 782 (t+1) 11 5 = false := by
    intro t ht h115 h105
    by_cases hp : t % 2 = 1
    · have pair := (until34 t (fun u _ h e => ⟨dark flank u h, diagonal ring u h e⟩)).2 ht hp
      rw [cell_succ]
      norm_num only
      rw [h115,h105,pair.1,pair.2]
      cases cell 782 t 11 6 <;> rfl
    · exact (paired t 11 5 (by omega)).trans h115

  obtain ⟨axis,support⟩ := interior protect

  intro t l
  by_cases h : t < 29
  · exact early t l h
  exact support t (by omega)
end OMA.R_oeis_a284025_R1_H1_R3

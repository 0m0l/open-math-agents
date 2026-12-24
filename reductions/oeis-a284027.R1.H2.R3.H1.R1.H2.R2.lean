import OMAReductions.R_oeis_a284027_R1_H2_R3_H1_R1
-- Credit: @drdedge
/-!
# Rule 782: a 54-site invariant with one exposed cell

Only (11,5) needs outside information. At odd times (11,4) is dark and
(12,5) and (11,6) agree under the two hypotheses. They may both be lit,
as they are at times 29 and 31. Thus (11,5) sees zero or two lit neighbours.
The diagonal sites use reflection. The oscillators (4,4) and (5,4) are free.

The grid and moving-axis certificates are due to @qu1r0ra. The paired
argument follows @thehalvo, in the form used by @Rakushiroii in R1.
-/
namespace OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R2
open OMA.S_oeis_a284027
open OMA.R_oeis_a284027_R1

def H1 : Prop := ∀ t : ℕ, 29 ≤ t → t % 2 = 1 → cell 782 t 11 4 = false
def H2 : Prop := ∀ t : ℕ, 29 ≤ t → t % 2 = 1 → cell 782 t 12 5 = cell 782 t 11 6

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284027.R1.H2.R3.H1.R1.H2.R1.lean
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

private theorem bandStep (t : ℕ) (ht : 22 ≤ t)
    (h : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false)
    (h2 : cell 782 t 2 0 = false) :
    ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 2 → cell 782 (t+1) x 0 = false := by
  apply mid_step t _ h h2
  clear h h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

set_option maxHeartbeats 9500000 in
set_option maxRecDepth 4096 in
private theorem start :
    cell 782 25 3 2 = false ∧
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
      cell 782 29 11 5 = false) := by
  have seed (t : ℕ) (ht : 22 ≤ t) (hu : t < 29) : cell 782 t 2 0 = false := by
    interval_cases t <;>
      simp only [cell_succ 27,cell_succ 26,cell_succ 25,cell_succ 24,cell_succ 23,cell_succ 22,
        cell_eq_gridVal 22 le_rfl,Int.reduceAdd,Int.reduceSub] <;> rfl
  refine ⟨?_, seed, ?_⟩
  all_goals
    simp only [cell_succ 28,cell_succ 27,cell_succ 26,cell_succ 25,cell_succ 24,
      cell_succ 23,cell_succ 22,cell_eq_gridVal 22 le_rfl,Int.reduceAdd,Int.reduceSub]
    repeat' constructor

end

set_option maxHeartbeats 8500000 in
private theorem interior (protect : ∀ t : ℕ, 29 ≤ t → cell 782 t 11 5 = false →
    cell 782 t 10 5 = false → cell 782 (t+1) 11 5 = false) :
    OMA.R_oeis_a284027_R1_H2_R3_H1_R1.H2 := by
  let band (t : ℕ) := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
  have init (t : ℕ) (ht : 22 ≤ t) (hu : t ≤ 29) : band t := by
    induction t, ht using Nat.le_induction with
    | base => exact mid_base
    | succ t ht ih => exact bandStep t ht (ih (by omega)) (start.2.1 t ht (by omega))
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
    | base => exact ⟨init 29 (by decide) le_rfl, start.2.2⟩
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
      refine ⟨bandStep t (by omega) bandT h2_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  have dark (t : ℕ) (ht : 22 ≤ t) (hp : t % 4 = 1) : cell 782 t 3 2 = false := by
    by_cases h : t = 25
    · subst t; exact start.1
    exact (state t (by omega)).2.2.2.2.2.1
  intro t ht hp
  exact (dark (t+4) (by omega) (by omega)).trans (dark t ht hp).symm

theorem main : H1 → H2 → OMA.R_oeis_a284027_R1_H2_R3_H1_R1.H2 := by
  intro off sync
  apply interior
  intro t ht h115 h105
  by_cases hp : t % 2 = 1
  · rw [cell_succ]
    norm_num only
    rw [h115, h105, off t ht hp, sync t ht hp]
    cases cell 782 t 11 6 <;> rfl
  · exact (paired t 11 5 (by omega)).trans h115

end OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R2

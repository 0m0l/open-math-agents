import OMAReductions.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R2
namespace OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R2_H1_R1
open OMA.S_oeis_a284027
open OMA.R_oeis_a284027_R1
/-!
If a collision were to occur for the first time, the preceding even shell
would be monochromatic. The two steps exclude its two possible colors.
The induction also establishes the sibling synchronization condition.
The grid and band certificates use the results of @qu1r0ra.
-/
def H1 : Prop := ∀ t : ℕ, 258 ≤ t → t%2 = 0 →
    ¬ (cell 782 t 13 3 = false ∧ cell 782 t 14 4 = false ∧ cell 782 t 13 5 = false ∧ cell 782 t 11 3 = false ∧ cell 782 t 12 2 = false)
def H2 : Prop := ∀ t : ℕ, 258 ≤ t → t%2 = 0 →
    ¬ (cell 782 t 13 3 = true ∧ cell 782 t 14 4 = true ∧ cell 782 t 13 5 = true ∧ cell 782 t 11 3 = true ∧ cell 782 t 12 2 = true)
section
private theorem bandStep (t : ℕ) (ht : 22 ≤ t)
    (h : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false)
    (h2 : cell 782 t 2 0 = false) :
    ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 2 → cell 782 (t+1) x 0 = false := by
  apply mid_step t _ h h2
  clear h h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
private theorem core (dark : H1) (light : H2) :
    OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R2.H1 ∧ OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R2.H2 := by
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
  have through (cutoff : ℕ)
      (pin : ∀ t : ℕ, 43 ≤ t → t < cutoff → t%2 = 1 →
        cell 782 t 13 4 = false ∨ cell 782 t 12 3 = false) (hc : 43 ≤ cutoff) :
      cell 782 cutoff 11 4 = false ∧ cell 782 cutoff 12 5 = cell 782 cutoff 11 6 ∧
      cell 782 cutoff 12 4 = true := by
    let band (t : ℕ) := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
    have init (t : ℕ) (ht : 22 ≤ t) (hu : t ≤ 43) : band t := by
      induction t, ht using Nat.le_induction with
      | base => exact mid_base
      | succ t ht ih => exact bandStep t ht (ih (by omega)) ((earlier t ht (by omega)).1)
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
        refine ⟨bandStep t (by omega) bandT h2_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    exact ⟨h11_4,h12_5.trans h11_6.symm,h12_4⟩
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
  have pin (t : ℕ) : 43 ≤ t → t%2 = 1 →
      cell 782 t 13 4 = false ∨ cell 782 t 12 3 = false := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht hp
      by_cases he : t < 258
      · exact early t ht he hp
      cases t with
      | zero => omega
      | succ t =>
        have w := through t (fun s hs le => ih s (by omega) hs) (by omega)
        have h0 := dark t (by omega) (by omega)
        have h1 := light t (by omega) (by omega)
        rw [cell_succ,cell_succ]
        norm_num only
        rw [w.2.2]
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
  · intro t ht hp
    by_cases h : t < 43
    · exact ((earlier t (by omega) h).2 ht hp).1
    exact (through t (fun a b _ => pin a b) (by omega)).1
  · intro t ht hp
    by_cases h : t < 43
    · exact ((earlier t (by omega) h).2 ht hp).2
    exact (through t (fun a b _ => pin a b) (by omega)).2.1
end
theorem main : H1 → H2 → OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R2.H1 := fun a b => (core a b).1
end OMA.R_oeis_a284027_R1_H2_R3_H1_R1_H2_R2_H1_R1

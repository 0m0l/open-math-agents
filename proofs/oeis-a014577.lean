import OMAStatements.S_oeis_a014577
import Mathlib

/-!
# A014577: the step directions of the Heighway dragon obey the conjectured row recursion

Shifting the turn sequence by a row length flips just the midpoint turn.
Induction on the step index then gives the direction of every step in the next row.
-/

namespace OMA.P014577

open OMA.S_oeis_a014577 Finset

lemma a_eq (n : ℕ) : a n = if n % 4 = 0 then 1 else if n % 4 = 2 then 0 else a (n / 2) := by
  rw [a]

lemma a_le_one : ∀ n, a n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [a_eq]
    split_ifs <;> first | omega | exact ih _ (by omega)

lemma a_pow_sub_one (m : ℕ) : a (2 ^ m - 1) = 1 := by
  induction m with
  | zero => rw [a_eq]; simp
  | succ m ih =>
    have h2 : 0 < 2 ^ m := by positivity
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [a_eq]
    rw [if_neg (by omega), if_neg (by omega), show (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 by omega]
    exact ih

lemma a_odd (j : ℕ) (h : j % 2 = 1) : a j = a (j / 2) := by
  rw [a_eq j, if_neg (by omega), if_neg (by omega)]

lemma shift (n : ℕ) (hn : 1 ≤ n) : ∀ j, j + 1 < 2 ^ n →
    a (2 ^ n + j) = if j + 1 = 2 ^ (n - 1) then 1 - a j else a j := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro j hj
    obtain rfl : j = 0 := by norm_num at hj; omega
    decide +kernel
  | succ n hn ih =>
    intro j hj
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 0 < 2 ^ (n - 1) := by positivity
    simp only [Nat.add_sub_cancel]
    by_cases h : j % 2 = 1
    · rw [a_odd (2 ^ (n + 1) + j) (by omega), a_odd j h,
        show (2 ^ (n + 1) + j) / 2 = 2 ^ n + j / 2 by omega, ih _ (by omega)]
      split_ifs <;> omega
    · rw [if_neg (by omega), a_eq (2 ^ (n + 1) + j), a_eq j]
      split_ifs <;> omega

/-- The turn after step `j`. -/
def t (j : ℕ) : GaussianInt := if a j = 1 then -I else I

lemma dir_succ (k : ℕ) : dir (k + 1) = dir k * t k := rfl

lemma t_shift (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j + 1 < 2 ^ n) :
    t (2 ^ n + j) = if j + 1 = 2 ^ (n - 1) then -t j else t j := by
  unfold t
  rw [shift n hn j hj]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (a_le_one j) with h | h <;>
    split_ifs <;> simp_all

lemma dir_shift (n : ℕ) (hn : 1 ≤ n) (hd : dir (2 ^ n) = 1) (i : ℕ) (hi : i ≤ 2 ^ n - 1) :
    dir (2 ^ n + i) = if 2 ^ (n - 1) ≤ i then dir i else -dir i := by
  have hp : 0 < 2 ^ (n - 1) := by positivity
  induction i with
  | zero => simp [hp.not_ge, hd, dir]
  | succ i ih =>
    rw [← Nat.add_assoc, dir_succ, dir_succ, ih (by omega), t_shift n hn i (by omega)]
    split_ifs <;> first | omega | ring

lemma dir_pow (n : ℕ) (hn : 1 ≤ n) : dir (2 ^ n) = 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hp : 2 ^ (n + 1) = 2 ^ n + (2 ^ n - 1) + 1 := by rw [pow_succ]; omega
    have hlast : t (2 ^ n + (2 ^ n - 1)) = -I := by
      have : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by rw [pow_succ]; omega
      rw [this]; unfold t; rw [if_pos (a_pow_sub_one _)]
    have hprev : t (2 ^ n - 1) = -I := by
      unfold t; rw [if_pos (a_pow_sub_one _)]
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 0 < 2 ^ (n - 1) := by positivity
    rw [hp, dir_succ, dir_shift n hn ih _ le_rfl, if_pos (by omega), hlast]
    have : dir (2 ^ n) = dir (2 ^ n - 1) * t (2 ^ n - 1) := by
      rw [← dir_succ, Nat.sub_add_cancel h1]
    rw [← ih, this, hprev]

lemma row_succ (n : ℕ) (hn : 1 ≤ n) :
    row (n + 1) = row n ++ ((row n).take (2 ^ (n - 1))).map (fun z => -z) ++
      (row n).drop (2 ^ (n - 1)) := by
  set h := 2 ^ (n - 1) with hh
  have h2 : 2 ^ n = h + h := by
    rw [hh, ← two_mul, ← pow_succ']; congr 1; omega
  have hd := dir_pow n hn
  have L1 : List.range (2 ^ (n + 1)) =
      List.range (2 ^ n) ++ (List.range (2 ^ n)).map (fun x => 2 ^ n + x) := by
    rw [pow_succ, mul_two, List.range_add]
  have L2 : List.range (2 ^ n) = List.range h ++ (List.range h).map (fun x => h + x) := by
    rw [h2, List.range_add]
  have T : ((List.range (2 ^ n)).map dir).take h = (List.range h).map dir := by
    rw [L2, List.map_append, List.take_left' (by simp)]
  have D : ((List.range (2 ^ n)).map dir).drop h =
      ((List.range h).map (fun x => h + x)).map dir := by
    rw [L2, List.map_append, List.drop_left' (by simp)]
  have S : ((List.range (2 ^ n)).map (fun x => 2 ^ n + x)).map dir =
      ((List.range h).map dir).map (fun z => -z) ++
        ((List.range h).map (fun x => h + x)).map dir := by
    rw [L2, List.map_append, List.map_append]
    congr 1
    · rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro i hi
      have hi' : i < h := List.mem_range.1 hi
      simp only [Function.comp_apply]
      rw [dir_shift n hn hd i (by omega), if_neg (by omega)]
    · rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi' : i < h := List.mem_range.1 hi
      simp only [Function.comp_apply]
      rw [dir_shift n hn hd (h + i) (by omega), if_pos (by omega)]
  unfold row
  rw [L1, List.map_append, S, T, D, List.append_assoc]

end OMA.P014577

theorem OMA.solution : type_of% @OMA.S_oeis_a014577.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, OMA.P014577.row_succ⟩ <;> decide +kernel

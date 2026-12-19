import OMAStatements.S_oeis_a273480
import Mathlib

namespace A273480Aux

open OMA.S_oeis_a273480

def step (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat +
      (g (i - 1) j).toNat + (g i (j + 1)).toNat + (g i (j - 1)).toNat))

lemma cell_succ (code t : ℕ) : cell code (t + 1) = step code (cell code t) := rfl

def pat (s : Bool) (L : List (ℤ × ℤ)) : ℤ → ℤ → Bool :=
  fun x y => if (x, y) ∈ L then !s else s

def inBox (L : List (ℤ × ℤ)) : Prop := ∀ p ∈ L, -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1

lemma pat_far (s : Bool) (L : List (ℤ × ℤ)) (hL : inBox L) (u v : ℤ)
    (h : ¬(-1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1)) : pat s L u v = s := by
  simp [pat, show (u, v) ∉ L from fun hm => h (hL _ hm)]

lemma step_pat {code : ℕ} {s s' : Bool} {L L' : List (ℤ × ℤ)} (hL : inBox L := by unfold inBox; decide)
    (hL' : inBox L' := by unfold inBox; decide)
    (hr : code.testBit (s.toNat + 2 * (s.toNat + s.toNat + s.toNat + s.toNat)) = s' := by decide)
    (hbox : ∀ x ∈ [-2, -1, 0, 1, 2], ∀ y ∈ [-2, -1, 0, 1, 2], step code (pat s L) x y = pat s' L' x y := by decide) :
    step code (pat s L) = pat s' L' := by
  funext x y
  by_cases h : (-2 ≤ x ∧ x ≤ 2) ∧ (-2 ≤ y ∧ y ≤ 2)
  · exact hbox x (by simp; omega) y (by simp; omega)
  · rw [pat_far s' L' hL' x y (by omega), step, pat_far s L hL x y (by omega),
      pat_far s L hL (x + 1) y (by omega), pat_far s L hL (x - 1) y (by omega),
      pat_far s L hL x (y + 1) (by omega), pat_far s L hL x (y - 1) (by omega), hr]

lemma s1 : cell 737 1 = pat true [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)] := by
  rw [cell_succ, show cell 737 0 = pat false [(0, 0)] by funext i j; simp [cell, pat]]
  exact step_pat

lemma sper (k : ℕ) : cell 737 (k + 2) = pat true [] := by
  induction k with
  | zero => rw [cell_succ, s1]; exact step_pat
  | succ k ih => rw [cell_succ, ih]; exact step_pat

lemma a_cl (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 12 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 12) / 3 := by
  induction n, hn using Nat.le_induction with
  | base => rw [show a 1 = 5 by decide]; norm_num
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [a, Finset.sum_range_succ, ← a]
    simp [ih, onCount, sper, pat]
    ring

end A273480Aux

open OMA.S_oeis_a273480 A273480Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273480.main := by
  have h0 : (a 0 : ℚ) = 1 := by norm_cast
  refine ⟨a_cl, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp [a_cl]
    ring
  · ext n
    rw [show ((1 : PowerSeries ℚ) - X) ^ 4 = 1 - C 4 * X + C 6 * X ^ 2 - C 4 * X ^ 3 + X ^ 4 by simp only [map_ofNat]; ring,
      show (1 + X + 16 * X ^ 2 - 15 * X ^ 3 + 5 * X ^ 4 : PowerSeries ℚ) = 1 + X + C 16 * X ^ 2 - C 15 * X ^ 3 + C 5 * X ^ 4 by simp only [map_ofNat]]
    simp [mul_sub, mul_add, ← mul_assoc, mul_comm _ (C _), coeff_mul_X_pow', coeff_one, coeff_X]
    rcases n with _ | _ | _ | _ | _ | n <;> simp [a_cl, h0] <;> ring

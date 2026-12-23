import OMAStatements.S_oeis_a273850
import Mathlib

namespace CAOEISA273850Aux


def pat (b : Bool) (L : List (ℤ × ℤ)) : ℤ → ℤ → Bool := fun i j => if (i, j) ∈ L then !b else b

def inBox (L : List (ℤ × ℤ)) : Prop := ∀ p ∈ L, -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2

lemma pat_far (b : Bool) (L : List (ℤ × ℤ)) (hL : inBox L) (u v : ℤ)
    (h : ¬(-2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ v ∧ v ≤ 2)) : pat b L u v = b := by
  unfold pat
  have hm : (u, v) ∉ L := fun hm => h (hL _ hm)
  simp [hm]

def seven : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

lemma mem_seven (x : ℤ) (h1 : -3 ≤ x) (h2 : x ≤ 3) : x ∈ seven := by
  unfold seven
  simp
  omega

def nxt (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat + (g (i - 1) j).toNat +
    (g i (j + 1)).toNat + (g i (j - 1)).toNat))

open OMA.S_oeis_a273850 in
lemma cell_succ (code t : ℕ) : cell code (t + 1) = nxt code (cell code t) := by
  funext i j
  rw [cell]
  rfl

open OMA.S_oeis_a273850 in
lemma cell_zero (code : ℕ) : cell code 0 = pat false [(0, 0)] := by
  funext i j
  unfold pat
  rw [cell]
  by_cases h : i = 0 ∧ j = 0
  · simp [h]
  · have h' : ¬ ((i, j) = ((0 : ℤ), (0 : ℤ))) := fun e => h (Prod.mk.injEq _ _ _ _ |>.mp e)
    simp [h, h']

lemma step_pat (code : ℕ) (b b' : Bool) (L L' : List (ℤ × ℤ)) (hL : inBox L) (hL' : inBox L')
    (hr : code.testBit (b.toNat + 2 * (b.toNat + b.toNat + b.toNat + b.toNat)) = b')
    (hbox : ∀ x ∈ seven, ∀ y ∈ seven, nxt code (pat b L) x y = pat b' L' x y) :
    nxt code (pat b L) = pat b' L' := by
  funext x y
  by_cases h : (-3 ≤ x ∧ x ≤ 3) ∧ (-3 ≤ y ∧ y ≤ 3)
  · exact hbox x (mem_seven x h.1.1 h.1.2) y (mem_seven y h.2.1 h.2.2)
  · rw [pat_far b' L' hL' x y (by omega)]
    unfold nxt
    rw [pat_far b L hL x y (by omega), pat_far b L hL (x + 1) y (by omega),
      pat_far b L hL (x - 1) y (by omega), pat_far b L hL x (y + 1) (by omega),
      pat_far b L hL x (y - 1) (by omega)]
    exact hr

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

open OMA.S_oeis_a273850 in
lemma st0 : cell 969 0 = pat false [(0, 0)] := cell_zero 969

open OMA.S_oeis_a273850 in
lemma st1 : cell 969 1 = pat true [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)] := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cell_succ, st0]
  exact step_pat 969 false true [(0, 0)] [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)] (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

open OMA.S_oeis_a273850 in
lemma st2 : cell 969 2 = pat true [(-1, -1), (-1, 1), (1, -1), (1, 1)] := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, cell_succ, st1]
  exact step_pat 969 true true [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)] [(-1, -1), (-1, 1), (1, -1), (1, 1)] (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

open OMA.S_oeis_a273850 in
lemma st3 : cell 969 3 = pat true [(-1, 0), (0, -1), (0, 1), (1, 0)] := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, cell_succ, st2]
  exact step_pat 969 true true [(-1, -1), (-1, 1), (1, -1), (1, 1)] [(-1, 0), (0, -1), (0, 1), (1, 0)] (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

open OMA.S_oeis_a273850 in
lemma st4 : cell 969 4 = pat true [(-1, -1), (-1, 1), (0, 0), (1, -1), (1, 1)] := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, cell_succ, st3]
  exact step_pat 969 true true [(-1, 0), (0, -1), (0, 1), (1, 0)] [(-1, -1), (-1, 1), (0, 0), (1, -1), (1, 1)] (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

open OMA.S_oeis_a273850 in
lemma st5 : cell 969 5 = pat true [] := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, cell_succ, st4]
  exact step_pat 969 true true [(-1, -1), (-1, 1), (0, 0), (1, -1), (1, 1)] [] (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

lemma stepA : nxt 969 (pat true []) = pat true [] :=
  step_pat 969 true true [] [] (by unfold inBox; decide) (by unfold inBox; decide) (by decide) (by decide)

open OMA.S_oeis_a273850 in
lemma stP (m : ℕ) : cell 969 (5 + m) = pat true [] := by
  induction m with
  | zero => exact st5
  | succ k ih => rw [← add_assoc, cell_succ, ih]; exact stepA

open OMA.S_oeis_a273850 in
lemma oc (t : ℕ) (h : 5 ≤ t) : (onCount 969 t : ℤ) = (2 * (t : ℤ) + 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = 5 + m := ⟨t - 5, by omega⟩
  simp [onCount, stP, pat]
  ring

open OMA.S_oeis_a273850 in
lemma a_eq (n : ℕ) (hn : 5 ≤ n) : (a n : ℚ) = 8 + 8 * (n : ℚ) := by
  unfold a
  rw [oc (n + 1) (by omega), oc n hn]
  push_cast
  ring

open OMA.S_oeis_a273850 in
lemma av (n : ℕ) : (a n : ℚ) = if n < 5 then ((([3, 17, 24, 31, 45] : List ℤ).getD n 0 : ℤ) : ℚ) else 8 + 8 * (n : ℚ) := by
  rcases Nat.lt_or_ge n 5 with h | h
  · rw [if_pos h]
    have : a n = ([3, 17, 24, 31, 45] : List ℤ).getD n 0 := by interval_cases n <;> decide +kernel
    rw [this]
  · rw [if_neg (by omega)]
    exact a_eq n h

end CAOEISA273850Aux

open OMA.S_oeis_a273850 CAOEISA273850Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a273850.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [a_eq n hn]
    ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 from by omega, Nat.add_sub_cancel, a_eq _ (by omega), a_eq (m + 1) (by omega), a_eq m (by omega)]
    push_cast
    ring
  · have hD : (((1 - PowerSeries.X) ^ 2) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-2) * PowerSeries.X ^ 1 + PowerSeries.C 1 * PowerSeries.X ^ 2 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : ((3 + 11 * PowerSeries.X - 7 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 4 - 11 * PowerSeries.X ^ 5 + 5 * PowerSeries.X ^ 6) : PowerSeries ℚ) =
        PowerSeries.C 3 * PowerSeries.X ^ 0 + PowerSeries.C 11 * PowerSeries.X ^ 1 + PowerSeries.C (-7) * PowerSeries.X ^ 2 + PowerSeries.C 7 * PowerSeries.X ^ 4 + PowerSeries.C (-11) * PowerSeries.X ^ 5 + PowerSeries.C 5 * PowerSeries.X ^ 6 := by
      simp only [map_ofNat, map_neg]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 8 with h | h
    · interval_cases n <;> norm_num [av]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      simp (disch := omega) [if_pos, if_neg, a_eq, Nat.cast_sub]
      ring

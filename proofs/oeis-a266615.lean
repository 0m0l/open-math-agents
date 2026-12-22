import OMAStatements.S_oeis_a266615
import Mathlib

namespace A266615Aux

/-- the rows have period 4 in `t` and are anchored at the right end `i = t` of the row -/
def p (t : ℕ) (i : ℤ) : Bool :=
  decide ((t % 4 = 0 ∧ i = t) ∨ (t % 4 = 1 ∧ ¬((t : ℤ) - 2 ≤ i ∧ i ≤ t)) ∨
    (t % 4 = 2 ∧ (i = (t : ℤ) - 2 ∨ i = t)) ∨ (t % 4 = 3 ∧ (i = (t : ℤ) - 2 ∨ i < (t : ℤ) - 4 ∨ (t : ℤ) < i)))

set_option maxHeartbeats 4000000 in
lemma tr (t : ℕ) (i : ℤ) (l c r : Bool) (hl : p t (i - 1) = l) (hc : p t i = c)
    (hr : p t (i + 1) = r) :
    p (t + 1) i = Nat.testBit 41 (4 * l.toNat + 2 * c.toNat + r.toNat) := by
  cases l <;> cases c <;> cases r <;>
    simp only [p, decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true, Bool.toNat_false,
      Nat.testBit_eq_decide_div_mod_eq] at hl hc hr ⊢ <;>
    norm_num <;> push_cast <;> omega

open OMA.S_oeis_a266615 in
lemma cellP (t : ℕ) : ∀ i, cell 41 t i = p t i := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = p 0 i
    unfold p
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> omega
  | succ k ih =>
    intro i
    show ruleOut 41 (cell 41 k (i - 1)) (cell 41 k i) (cell 41 k (i + 1)) = p (k + 1) i
    rw [ih, ih, ih]
    exact (tr k i _ _ _ rfl rfl rfl).symm

open OMA.S_oeis_a266615 in
lemma on_step (t : ℕ) : onCount 41 (t + 4) = onCount 41 t + (if t % 2 = 0 then 0 else 8) := by
  unfold onCount
  rw [show 2 * (t + 4) + 1 = 8 + (2 * t + 1) by ring, Finset.sum_range_add]
  have hmain : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 41 (t + 4) (((8 + j : ℕ) : ℤ) - ((t + 4 : ℕ) : ℤ)) then 1 else 0) =
      (if cell 41 t ((j : ℤ) - (t : ℤ)) then 1 else 0) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [cellP, cellP]
    have e : p (t + 4) (((8 + j : ℕ) : ℤ) - ((t + 4 : ℕ) : ℤ)) = p t ((j : ℤ) - (t : ℤ)) := by
      unfold p
      apply decide_eq_decide.mpr
      push_cast
      constructor <;> intro h' <;> omega
    rw [e]
  have hhead : ∀ j ∈ Finset.range 8,
      (if cell 41 (t + 4) ((j : ℤ) - ((t + 4 : ℕ) : ℤ)) then 1 else 0) =
      (if t % 2 = 0 then 0 else 1) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [cellP]
    have e : p (t + 4) ((j : ℤ) - ((t + 4 : ℕ) : ℤ)) = decide (t % 2 = 1) := by
      unfold p
      apply decide_eq_decide.mpr
      push_cast
      constructor <;> intro h' <;> omega
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hmain, Finset.sum_congr rfl hhead]
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega

open OMA.S_oeis_a266615 in
lemma ha : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 6 ∧ a 4 = 7 ∧ a 5 = 15 ∧ a 6 = 17 := by decide

-- As in the merged proof: a (k + 1) = a k + onCount (k + 1) and onCount (t + 4) = onCount t + (0 or 8).
open OMA.S_oeis_a266615 in
lemma recQ (m : ℕ) : (a (m + 7) : ℚ) = a (m + 6) + a (m + 5) - a (m + 4) + a (m + 3)
    - a (m + 2) - a (m + 1) + a m := by
  have h k : a (k + 1) = a k + onCount 41 (k + 1) := by simp [a, Finset.sum_range_succ]
  have := h (m + 6); have := h (m + 4); have := h (m + 2); have := h m
  have := on_step (m + 3); have := on_step (m + 1)
  simp only [add_assoc, Nat.reduceAdd] at *
  norm_cast
  split_ifs at * <;> omega

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A266615Aux

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a266615 A266615Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266615.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    simp only [Nat.reduceSubDiff, add_tsub_cancel_right]
    exact recQ m
  · have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-1) * PowerSeries.X ^ 1 + PowerSeries.C (-1) * PowerSeries.X ^ 2 + PowerSeries.C 1 * PowerSeries.X ^ 3 + PowerSeries.C (-1) * PowerSeries.X ^ 4 + PowerSeries.C 1 * PowerSeries.X ^ 5 + PowerSeries.C 1 * PowerSeries.X ^ 6 + PowerSeries.C (-1) * PowerSeries.X ^ 7 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 + X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 5 * X ^ 5 : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 1 * PowerSeries.X ^ 2 + PowerSeries.C 3 * PowerSeries.X ^ 3 + PowerSeries.C (-2) * PowerSeries.X ^ 4 + PowerSeries.C 5 * PowerSeries.X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> norm_num [ha] <;> simp only [add_assoc, Nat.reduceAdd, Nat.reduceSubDiff, Nat.reduceEqDiff] at * <;> norm_num <;> linarith [recQ n]

import OMAStatements.S_mo_275572
import Mathlib

-- Problem: mo-275572
-- Upstream: https://mathoverflow.net/questions/275572
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_275572 Finset

namespace OMA.Aux_mo_275572

lemma prod_eq_range {R : Type} [CommRing R] (n : ℕ) (f : ℕ → R) :
    prodFin n f = ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp [prodFin]
  | succ n ih => rw [prodFin, ih, prod_range_succ]

lemma sum_eq_range {R : Type} [CommRing R] (n : ℕ) (f : ℕ → R) :
    sumFin n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, sum_range_succ]

lemma reflect_shift (m j : ℕ) (hj : j < m) :
    spehShift m (m - 1 - j) = -spehShift m j := by
  unfold spehShift
  rw [Nat.cast_sub (show j ≤ m - 1 by omega)]
  ring

end OMA.Aux_mo_275572

open OMA.Aux_mo_275572

theorem OMA.solution : type_of% @OMA.S_mo_275572.main := by
  refine ⟨?_, reflect_shift, ?_, ?_, ?_, ?_⟩
  · intros
    simp only [spehEulerInv, localEulerInv, mul_assoc]
  · intro m _
    rw [sum_eq_range]
    have h := sum_range_reflect (spehShift m) m
    have e : (∑ j ∈ range m, spehShift m (m - 1 - j)) =
        ∑ j ∈ range m, -spehShift m j :=
      sum_congr rfl fun j hj => reflect_shift m j (mem_range.mp hj)
    rw [h, sum_neg_distrib] at e
    linarith
  · intro K _ m L D eps h s
    simp only [spehCompletedL, prod_eq_range, h, prod_mul_distrib]
    apply congrArg (_ * ·)
    rw [← prod_range_reflect (fun j => D (1 - s + spehShift m j)) m]
    refine prod_congr rfl fun j hj => ?_
    rw [reflect_shift m j (mem_range.mp hj)]
    congr 1
    ring
  · intros
    simp [spehEulerInv, localEulerInv, prodFin]
  · intro m hm
    constructor
    · unfold spehEulerInv
      rw [prod_eq_range]
      apply prod_eq_zero (mem_range.mpr (show m - 1 < m by omega))
      simp only [prodFin, one_mul]
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
        show 2 * ((m - 1 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) + (1 - (m : ℤ)) = 0 by omega,
        zpow_zero, sub_self]
    · apply pow_ne_zero
      simp only [localEulerInv, prodFin, one_mul]
      exact ne_of_gt (sub_pos.mpr (zpow_lt_one_of_neg₀ (by norm_num) (by omega)))
